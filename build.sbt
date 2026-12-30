import fixed.build.{FixedArchitecture, FixedNative, FixedSite, FixedSpecSplit, FixedSyntax}
import laika.config.SyntaxHighlighting

ThisBuild / scalaVersion := "3.10.1"
ThisBuild / organization := "com.fixed"
ThisBuild / version := "0.1.0-SNAPSHOT"

// sbt-typelevel (pulled in by sbt-typelevel-site, see the `docs` project below) evaluates
// sbt-git's `git.gitUncommittedChanges` at load, and its bundled JGit cannot handle linked
// git worktrees ("Bare Repository has neither a working tree, nor an index"). Pin the key so
// the build loads in worktree checkouts; nothing in this build consumes it (the version is
// static above), so the pinned value is inert.
ThisBuild / git.gitUncommittedChanges := false

ThisBuild / scalacOptions ++= Seq(
  "-feature",
  "-deprecation",
  "-unchecked",
  "-Wunused:all",
  "-Wvalue-discard",
  "-Werror",
  "-source:3.10"
)

// Point git at the committed hooks in .githooks/ whenever the build loads,
// so the pre-commit gate (`sbt check test`) is active for anyone using sbt.
Global / onLoad := {
  val previous = (Global / onLoad).value
  val base = (LocalRootProject / baseDirectory).value
  previous.andThen { state =>
    import scala.sys.process._
    val hooks = base / ".githooks"
    if (hooks.isDirectory && (base / ".git").exists) {
      val current = scala.util.Try(Process(Seq("git", "config", "--get", "core.hooksPath"), base).!!.trim).getOrElse("")
      if (current != ".githooks") {
        val rc = Process(Seq("git", "config", "core.hooksPath", ".githooks"), base).!
        if (rc == 0) state.log.info(s"git hooks: core.hooksPath set to .githooks (was '${current}')")
        else state.log.warn("git hooks: could not set core.hooksPath; run `git config core.hooksPath .githooks`")
      }
    }
    state
  }
}

// Scalafix semantic rules (RemoveUnused, OrganizeImports) read SemanticDB.
ThisBuild / semanticdbEnabled := true

// Mutation testing (stryker4s): a report on what the tests miss, never a gate. Each mutant runs the tests, so
// always name the files and the suites that guard them; the whole suite takes minutes. The script does it:
//   .claude/skills/improve-test-leverage/scripts/qa.sh mutate source/SourceFile.scala source.SourceFileSuite
// String literals are messages here, which no test should pin one by one.
ThisBuild / strykerExcludedMutations := Seq("StringLiteral")
ThisBuild / strykerReporters := Seq("console", "json", "html")
ThisBuild / strykerThresholdsBreak := 0
// Each runner of a suite that ships programs starts several `clang`s: more of them overload the machine, and a test
// that then times out counts as a kill.
ThisBuild / strykerConcurrency := 3

// Copy-paste detection: PMD CPD in an isolated config, forked, so its
// Scala 2.13 deps never touch the compiler classpath. Fails on any
// duplicate block of >= cpdMinTokens tokens.
val pmdVersion = "7.30.0"
val cpdMinTokens = 25
lazy val Cpd = config("cpd").hide
lazy val cpd = taskKey[Unit]("Run PMD CPD copy-paste detection over compiler sources")
lazy val architecture = taskKey[Unit]("Check the packages of the compiler against the rules in wiremap/model.txt")
lazy val architectureUpdate = taskKey[Unit]("Write the packages of the compiler and their uses to wiremap/")
lazy val architectureFound = taskKey[(Seq[String], Seq[(File, String)])]("What `architecture` finds")
lazy val launcher = taskKey[File]("Write target/fixed, a script that runs the compiler without sbt")
lazy val nativeImage = taskKey[File]("Write target/native/fixed, the compiler built ahead of time by GraalVM")

import _root_.scalafix.sbt.{BuildInfo => ScalafixBuildInfo}

// Custom scalafix rules (.claude/skills/scalafix-rule). Rules are Scala 3 compiled against
// scalafix-core's 2.13 artifact; scalafix-testkit is published per full Scala version, so the
// test harness pins the newest one available.
val scalafixTestkitScala = "3.10.0"

lazy val `scalafix-rules` = (project in file("scalafix/rules"))
  .disablePlugins(ScalafixPlugin)
  .settings(
    publish / skip := true,
    libraryDependencies +=
      ("ch.epfl.scala" %% "scalafix-core" % ScalafixBuildInfo.scalafixVersion).cross(CrossVersion.for3Use2_13),
    scalacOptions --= Seq("-Werror")
  )

lazy val `scalafix-input` = (project in file("scalafix/input"))
  .disablePlugins(ScalafixPlugin, ScalafmtPlugin) // testkit fixtures: formatting would move asserts
  .settings(publish / skip := true, scalacOptions --= Seq("-Werror", "-Wunused:all", "-Wvalue-discard"))

lazy val `scalafix-output` = (project in file("scalafix/output"))
  .disablePlugins(ScalafixPlugin, ScalafmtPlugin) // testkit fixtures: formatting would move asserts
  .settings(publish / skip := true, scalacOptions --= Seq("-Werror", "-Wunused:all", "-Wvalue-discard"))

lazy val `scalafix-tests` = (project in file("scalafix/tests"))
  .dependsOn(`scalafix-input`, `scalafix-rules`)
  .enablePlugins(ScalafixTestkitPlugin)
  .disablePlugins(ScalafixPlugin)
  .settings(
    publish / skip := true,
    scalaVersion := scalafixTestkitScala,
    scalacOptions --= Seq("-Werror"),
    libraryDependencies +=
      ("ch.epfl.scala" % "scalafix-testkit" % ScalafixBuildInfo.scalafixVersion % Test).cross(CrossVersion.full),
    scalafixTestkitOutputSourceDirectories := (`scalafix-output` / Compile / sourceDirectories).value,
    scalafixTestkitInputSourceDirectories := (`scalafix-input` / Compile / sourceDirectories).value,
    scalafixTestkitInputClasspath := (`scalafix-input` / Compile / fullClasspath).value,
    scalafixTestkitInputScalacOptions := (`scalafix-input` / Compile / scalacOptions).value,
    scalafixTestkitInputScalaVersion := (`scalafix-input` / Compile / scalaVersion).value
  )

lazy val compiler = (project in file("compiler"))
  .dependsOn(`scalafix-rules` % ScalafixConfig)
  .settings(
    name := "fixed-compiler",
    libraryDependencies ++= Seq(
      "dev.constructive" %% "eo" % "2.1.1", // brings cats-core
      "dev.constructive" %% "eo-generics" % "2.1.1", // lens / prism / plate macros
      "dev.constructive" %% "eo-edit" % "2.1.1", // `edit`, nested copies; compile-time only
      "dev.constructive" %% "eo-schemes" % "2.1.1", // folds of `Type`
      ("io.github.uuverifiers" %% "princess" % "2026-05-20").cross(CrossVersion.for3Use2_13),
      "org.scalameta" %% "munit" % "1.3.7" % Test
    ),
    // Suite tests parse the full `examples/` corpus inside hot loops
    // (CorruptionResilienceSuite × 200 iterations). Fork with a
    // generous heap and pin baseDirectory to the repo root so the
    // example files resolve.
    Test / fork := true,
    // The suites run side by side in the one JVM, a thread for each processor it sees. Eight at most: each suite
    // that ships programs starts several `clang`s, and tests have time limits.
    Test / testForkedParallel := true,
    Test / javaOptions ++= Seq("-Xmx4g", s"-XX:ActiveProcessorCount=${sys.runtime.availableProcessors.min(8)}"),
    // The runtime's bitcode is kept there, away from the user's.
    Test / envVars += "XDG_CACHE_HOME" -> (target.value / "cache").getPath,
    Test / baseDirectory := (ThisBuild / baseDirectory).value,
    // `Main` calls sys.exit, so run it in a forked JVM rooted at the repo (example paths resolve).
    run / fork := true,
    run / baseDirectory := (ThisBuild / baseDirectory).value
  )

// JMH benchmarks for the front end. Not aggregated: run explicitly with
// `sbt "bench/Jmh/run -prof gc"`.
lazy val bench = (project in file("bench"))
  .dependsOn(compiler)
  .enablePlugins(JmhPlugin)
  .settings(
    name := "fixed-bench",
    publish / skip := true,
    // JMH state classes need `var` fields and loops; generated code trips -Werror lints.
    scalacOptions --= Seq("-Werror", "-Wunused:all", "-Wvalue-discard")
  )

// Docs site — Laika + Helium via sbt-typelevel-site, the same mechanism as the
// sister project eo (eo.constructive.dev). Rooted at `site/` on disk, named `docs`
// in sbt so `sbt docs/tlSite` / `sbt docs/tlSitePreview` read naturally. Kept out
// of the root aggregator so plain `sbt check test` stays fast;
// .github/workflows/deploy-site.yml builds it and deploys to Cloudflare Pages
// (fixed.constructive.dev).
lazy val docs = (project in file("site"))
  .enablePlugins(TypelevelSitePlugin)
  .settings(
    name := "fixed-docs",
    publish / skip := true,
    // Disable sbt-typelevel-site's default gh-pages publish step: production is
    // served from Cloudflare Pages via .github/workflows/deploy-site.yml and
    // GitHub Pages is not used on this repo (same as eo).
    tlSitePublishBranch := None,
    tlSitePublishTags := false,
    // Laika 1.3 has no highlight.js integration; register the language's
    // highlighter with the built-in registry. Defined in project/FixedSyntax.scala
    // because `laikaExtensions` is evaluated on the build-definition classpath.
    laikaExtensions += SyntaxHighlighting.withSyntax(FixedSyntax),
    // benchmarks.md holds the bars that bench/languages/run.py writes, as HTML.
    laikaConfig ~= { _.withRawContent },
    laikaTreeProcessors += LaikaTreeProcessor(FixedSpecSplit.processTree),
    // The sidebar and the reading order are written by hand in
    // project/FixedSite.scala: fail the build when a page or a spec is
    // missing from them. What mdoc wrote of compiler/architecture.md gets the
    // packages of wiremap/model.txt; `tlSitePreview` shows the page without them.
    laikaSite := laikaSite.dependsOn(Def.task {
      FixedSite.verify((ThisBuild / baseDirectory).value / "spec", mdocIn.value)
      FixedArchitecture.fill(mdocOut.value / "compiler" / "architecture.md", (ThisBuild / baseDirectory).value)
    }).value,
    // The plugin's mdocIn default is the ROOT `docs/` directory, which holds
    // internal plans/decisions/baselines the public site should not ingest.
    // Point it at the site's own docs directory.
    mdocIn := (ThisBuild / baseDirectory).value / "site" / "docs",
    // Laika's input tree is mdoc's output by default. Append the language spec
    // itself so the site serves it straight from `spec/` — one source of truth,
    // no duplicated spec copies to keep in sync; the .ebnf grammar rides along
    // as a static file. Internal working notes (`docs/`) stay off the site,
    // mirroring eo's exclusion of its own internal notes.
    Laika / sourceDirectories += (ThisBuild / baseDirectory).value / "spec",
    // Helium theme config — same constructive.dev brand identity as
    // eo.constructive.dev: indigo accent, OS-driven dark mode, top nav with
    // the brand favicon and the GitHub source link.
    tlSiteHelium ~= {
      import laika.ast.{Image, Path}
      import laika.helium.config.{HeliumIcon, IconLink, ImageLink, TextLink}
      import laika.theme.config.Color
      _.all
        .themeColors(
          primary = Color.hex("3b3b8c"),
          primaryMedium = Color.hex("8585c5"),
          primaryLight = Color.hex("eaeaf5"),
          secondary = Color.hex("5e5eb8"),
          text = Color.hex("23272e"),
          background = Color.hex("ffffff"),
          bgGradient = (Color.hex("ffffff"), Color.hex("ffffff"))
        )
        .site
        .darkMode
        .themeColors(
          primary = Color.hex("7878d6"),
          primaryMedium = Color.hex("5e5eb8"),
          primaryLight = Color.hex("2d333b"),
          secondary = Color.hex("a3a3e6"),
          text = Color.hex("e6edf3"),
          background = Color.hex("1f242b"),
          bgGradient = (Color.hex("1f242b"), Color.hex("23272e"))
        )
        .site
        .mainNavigation(appendLinks = FixedSite.navigation)
        .site
        .topNavigationBar(
          // Home link: project name as a text link to the site root.
          // Helium's default home link (`DynamicHomeLink.default`)
          // expects a configured landing page; we don't have one.
          homeLink = TextLink.internal(Path.Root / "index.md", "Fixed"),
          // Right-side nav: constructive.dev favicon (back to brand
          // site) first, GitHub source link second.
          navLinks = Seq(
            ImageLink.external(
              "https://www.constructive.dev/",
              Image.external("https://www.constructive.dev/assets/img/favicon.svg")
            ),
            IconLink.external(
              "https://github.com/Constructive-Programming/fixed",
              HeliumIcon.github
            )
          )
        )
        .site
        .internalCSS(Path.Root / "css" / "site.css")
    }
  )

lazy val root = (project in file("."))
  .aggregate(compiler, `scalafix-tests`)
  .dependsOn(`scalafix-rules` % ScalafixConfig)
  .configs(Cpd)
  .settings(
    name := "fixed",
    publish / skip := true,
    Compile / run := (compiler / Compile / run).evaluated,
    libraryDependencies ++= Seq(
      "net.sourceforge.pmd" % "pmd-cli" % pmdVersion % Cpd,
      "net.sourceforge.pmd" % "pmd-scala_2.13" % pmdVersion % Cpd
    ),
    cpd := {
      val cp = Classpaths.managedJars(Cpd, classpathTypes.value, update.value).map(_.data)
      val src = (compiler / Compile / sourceDirectories).value.filter(_.exists)
      val args = Seq(
        "-cp",
        cp.mkString(java.io.File.pathSeparator),
        "net.sourceforge.pmd.cli.PmdCli",
        "cpd",
        "--language",
        "scala",
        "--minimum-tokens",
        cpdMinTokens.toString
      ) ++
        src.flatMap(d => Seq("--dir", d.getAbsolutePath))
      val code = Fork.java(ForkOptions(), args)
      code match {
        case 0 => ()
        case 4 => throw new MessageOnlyException("CPD found duplicated code (see report above)")
        case n => throw new MessageOnlyException(s"CPD failed to run (exit $n)")
      }
    },
    architectureFound := {
      val uses = (compiler / Compile / compile).value match {
        case a: sbt.internal.inc.Analysis => a.relations.internalClassDep.all.toSeq
        case other                        => sys.error(s"not an analysis: $other")
      }
      FixedArchitecture(baseDirectory.value, uses)
    },
    architectureUpdate := architectureFound.value._2.foreach { case (file, text) => IO.write(file, text) },
    architecture := {
      val (wrong, stale) = architectureFound.value
      val old = stale.map { case (f, _) => s"${f.getName} is not up to date: run `sbt architectureUpdate`" }
      if ((wrong ++ old).nonEmpty) throw new MessageOnlyException((wrong ++ old).mkString("\n"))
    },
    // The compiler runs for a few seconds: the JVM's second compiler and its parallel collector cost more than they
    // save, and an archive of the loaded classes (made by one run here) saves their loading. A JVM that cannot use the
    // archive runs without it.
    launcher := {
      val classpath = (compiler / Runtime / fullClasspathAsJars).value.files.mkString(java.io.File.pathSeparator)
      val script = target.value / "fixed"
      val work = target.value / "launcher"
      val archive = work / "fixed.jsa"
      val jvm = file(sys.props("java.home")) / "bin" / "java"
      val options = Seq("-XX:TieredStopAtLevel=1", "-XX:+UseSerialGC", "-cp", classpath)
      val example = baseDirectory.value / "examples" / "01_basics.fixed"
      IO.delete(work)
      IO.createDirectory(work)
      val first = Seq("fixed.Main", "ship", example.getPath, "-o", (work / "example").getPath)
      scala.sys.process
        .Process((jvm.getPath +: s"-XX:ArchiveClassesAtExit=$archive" +: options) ++ first)
        .!(scala.sys.process.ProcessLogger(_ => ()))
      val shared = Seq(s"-XX:SharedArchiveFile=$archive", "-Xlog:disable")
      val words = (jvm.getPath +: (shared ++ options)).map(w => "'" + w.replace("'", "'\\''") + "'")
      IO.write(script, words.mkString("#!/bin/sh\nexec ", " ", " fixed.Main \"$@\"\n"))
      script.setExecutable(true)
      streams.value.log.info(s"wrote $script")
      script
    },
    nativeImage := {
      val jars = (compiler / Runtime / fullClasspathAsJars).value.files
      val work = target.value / "native"
      val image = work / "fixed"
      val log = streams.value.log
      val graal = sys.env.get("GRAALVM_HOME").map(file)
      val tool = graal.fold("native-image")(home => (home / "bin" / "native-image").getPath)
      val notices = baseDirectory.value / "THIRD_PARTY_LICENSES.md"
      val libraries = (compiler / Runtime / managedClasspath).value.flatMap(_.get(moduleID.key)).map(_.name)
      val unnamed = libraries.map(_.replaceAll("_[0-9.]+$", "")).filterNot(n => IO.read(notices).contains(s"`$n`"))
      if (unnamed.nonEmpty) sys.error(s"$notices has no licence of ${unnamed.mkString(", ")}")
      IO.delete(work)
      val licenses = work / "licenses"
      IO.copy(Seq(notices, baseDirectory.value / "LICENSE").map(f => f -> licenses / f.getName))
      graal.fold[Unit](log.warn(s"GRAALVM_HOME is not set: GraalVM's licences are not in $licenses")) { home =>
        IO.copyFile(home / "LICENSE_NATIVEIMAGE.txt", licenses / "graalvm" / "LICENSE_NATIVEIMAGE.txt")
        IO.copyDirectory(home / "legal" / "java.base", licenses / "graalvm" / "java.base")
      }
      // A lookup that the metadata misses ends the program with its name: caught as any other failure, it would be a
      // property without a proof.
      val command = Seq(
        tool,
        // Every x86-64 processor, as for what `ship` builds; the default needs one of about 2013. It costs up to 5 %.
        "-march=compatibility",
        "--initialize-at-build-time",
        "--exact-reachability-metadata",
        "-R:MissingRegistrationReportingMode=Exit",
        FixedNative.withOffsets(jars).mkString("--initialize-at-run-time=", ",", ""),
        "-cp",
        jars.mkString(java.io.File.pathSeparator),
        "-o",
        image.getPath,
        "fixed.NativeMain"
      )
      val exit = scala.sys.process.Process(command, work).!(log)
      if (exit != 0) sys.error(s"$tool ended with $exit")
      image
    },
    addCommandAlias("check", "scalafmtCheckAll; scalafmtSbtCheck; scalafixAll --check; cpd; architecture"),
    addCommandAlias("fix", "scalafixAll; scalafmtAll; scalafmtSbt; architectureUpdate")
  )
