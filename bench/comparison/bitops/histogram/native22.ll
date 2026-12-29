; fx.flat
%fx.codes = type { ptr, ptr }
%fx.witness = type { i64, ptr, ptr, ptr, i64, ptr, [6 x i64] }
@str.1 = private unnamed_addr constant <{ i64, i16, i16, i32, i64, [38 x i8] }> <{ i64 -1, i16 0, i16 0, i32 0, i64 37, [38 x i8] c"/tmp/tmp67q67qfx/native22.fixed:26:21\00" }>, align 8
define internal ptr @fx_lane.41(ptr %env, i64 %from, i64 %to) {
  %p0 = getelementptr inbounds { ptr, i64, i64 }, ptr %env, i32 0, i32 0
  %a0 = load ptr, ptr %p0
  %r = call ptr @"fx_u_Array of u32.tabulateLoop@3:lambda.17"(ptr %a0, i64 %from, i64 %to)
  ret ptr %r
}
@fx_site.41 = internal global [2 x i64] zeroinitializer
define internal ptr @fx_lane.48(ptr %env, i64 %from, i64 %to) {
  %p0 = getelementptr inbounds { ptr, i64, i64 }, ptr %env, i32 0, i32 0
  %a0 = load ptr, ptr %p0
  %r = call ptr @"fx_u_Array of u32.tabulateLoop@3:lambda.259"(ptr %a0, i64 %from, i64 %to)
  ret ptr %r
}
@fx_site.48 = internal global [2 x i64] zeroinitializer

declare void @fx_dup(ptr)
declare void @fx_drop(ptr)
declare void @fx_panic_arith(i32, ptr) cold noreturn
declare void @fx_abort_arith(i64, i32, ptr) cold
declare void @fx_ref_dup(i64)
declare void @fx_ref_drop(i64)
declare i64 @fx_ref_copy(i64)
declare ptr @fx_alloc(i32, i32, i64)
declare ptr @fx_alloc_at(ptr, i32, i32, i64)
declare ptr @fx_dest_alloc(ptr, i32, i32, i64)
declare ptr @fx_frame_own(ptr)
declare ptr @fx_frame_alloc(ptr, i32, i32, i64)
declare ptr @fx_frame_alloc_bare(ptr, i32, i32, i64)
declare void @fx_frame_reset(ptr, ptr)
declare i64 @fx_imm_put(i64, i64, i64, i64)
@fx_marks = external constant [256 x { i64, i16, i16, i32 }]
@fx_frame_a = external thread_local(localexec) global { ptr, ptr, ptr }
declare i64 @fx_slot_load(ptr, ptr, ptr)
declare void @fx_slot_store(ptr, i64, ptr)
declare i64 @fx_slot_copy(i64, ptr, ptr)
declare void @fx_slot_dup(i64, ptr)
declare void @fx_slot_drop(i64, ptr)
declare i64 @fx_unfit(i64, ptr, i64, ptr)
declare i64 @fx_fit(i64, ptr, i64)
declare i64 @fx_data_new(ptr, i64, ptr, ptr)
declare i64 @fx_data_get(i64, ptr, i64, i64, ptr)
declare i32 @fx_data_tag(i64, ptr)
declare ptr @fx_alloc_fit(ptr, i32, i32, i64)
declare void @fx_imm_keep(i64)
declare i64 @fx_imm_copy(i64)
declare void @fx_many_dup(i64)
declare void @fx_many_drop(i64)
declare i64 @fx_many_copy(i64)
declare float @fx_u64_to_f32(i64 )
declare i64 @fx_f32_to_u64(float )
declare double @fx_u64_to_f64(i64 )
declare i64 @fx_f64_to_u64(double )
declare i1 @fx_aborting()
declare ptr @fx_show_u64(i64)
declare void @fx_print_line(ptr)
declare i64 @fx_array_len(ptr)
declare ptr @fx_array_new(i64, i64)
declare ptr @fx_lanes(ptr, i64, i64, ptr, ptr, ptr)
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
declare i32 @fx_array_get_32(ptr, i64)
declare ptr @fx_array_own(ptr, i64)
declare void @fx_array_put_32(ptr, i64, i32)
declare ptr @fx_array_alone(ptr, i64)

define i8 @"fx_u_main"() {
entry:
  br label %loop
loop:
  %t.212 = call ptr @"fx_u_generate!0"(i64 4194304)
  %t.311 = call ptr @"fx_u_count[Array of u32]"(ptr %t.212)
  %aborting.1 = call i1 @fx_aborting()
  br i1 %aborting.1, label %then.1, label %else.1
then.1:
  call void @fx_drop(ptr %t.311)
  br label %join.1
else.1:
  %t.340 = call i32 @"fx_u_digest[Array of u32]!0"(ptr %t.311)
  %w.342 = zext i32 %t.340 to i64
  %s.341 = call ptr @fx_show_u64(i64 %w.342)
  call void @fx_print_line(ptr %s.341)
  call void @fx_drop(ptr %s.341)
  br label %join.1
join.1:
  %exit.1 = phi i8 [ 0, %then.1 ], [ 0, %else.1 ]
  ret i8 0
}

define internal i64 @"fx_u_mix"(ptr %w.N.532, ptr %t.N.532.Bits, i64 %x.19, i64 %fx.result) {
entry:
  %fx.words.5 = alloca [8 x i64]
  %fx.words.12 = alloca [8 x i64]
  %fx.words.19 = alloca [8 x i64]
  %fx.words.26 = alloca [8 x i64]
  %fx.words.33 = alloca [8 x i64]
  br label %loop
loop:
  %wop.2.k = load i64, ptr %w.N.532
  %wop.2.r = icmp ne i64 %wop.2.k, 0
  br i1 %wop.2.r, label %wref.2, label %wend.2
wref.2:
  call void @fx_slot_dup(i64 %x.19, ptr %w.N.532)
  br label %wend.2
wend.2:
  %code.3.p = getelementptr inbounds %fx.codes, ptr %t.N.532.Bits, i32 4, i32 1
  %code.3 = load ptr, ptr %code.3.p
  %wa.6 = ptrtoint ptr %fx.words.5 to i64
  %t.20.s = call i64 %code.3(ptr %t.N.532.Bits, i64 %x.19, i64 13, i64 %wa.6)
  %aborting.6 = call i1 @fx_aborting()
  br i1 %aborting.6, label %then.7, label %else.7
then.7:
  %wop.8.k = load i64, ptr %w.N.532
  %wop.8.r = icmp ne i64 %wop.8.k, 0
  br i1 %wop.8.r, label %wref.8, label %wend.8
wref.8:
  call void @fx_slot_drop(i64 %t.20.s, ptr %w.N.532)
  br label %wend.8
wend.8:
  %wop.9.k = load i64, ptr %w.N.532
  %wop.9.r = icmp ne i64 %wop.9.k, 0
  br i1 %wop.9.r, label %wref.9, label %wend.9
wref.9:
  call void @fx_slot_drop(i64 %x.19, ptr %w.N.532)
  br label %wend.9
wend.9:
  br label %join.7
else.7:
  %code.10.p = getelementptr inbounds %fx.codes, ptr %t.N.532.Bits, i32 2, i32 1
  %code.10 = load ptr, ptr %code.10.p
  %wa.13 = ptrtoint ptr %fx.words.12 to i64
  %t.21.s = call i64 %code.10(ptr %t.N.532.Bits, i64 %x.19, i64 %t.20.s, i64 %wa.13)
  %aborting.5 = call i1 @fx_aborting()
  br i1 %aborting.5, label %then.14, label %else.14
then.14:
  %wop.15.k = load i64, ptr %w.N.532
  %wop.15.r = icmp ne i64 %wop.15.k, 0
  br i1 %wop.15.r, label %wref.15, label %wend.15
wref.15:
  call void @fx_slot_drop(i64 %t.21.s, ptr %w.N.532)
  br label %wend.15
wend.15:
  br label %join.14
else.14:
  %wop.16.k = load i64, ptr %w.N.532
  %wop.16.r = icmp ne i64 %wop.16.k, 0
  br i1 %wop.16.r, label %wref.16, label %wend.16
wref.16:
  call void @fx_slot_dup(i64 %t.21.s, ptr %w.N.532)
  br label %wend.16
wend.16:
  %code.17.p = getelementptr inbounds %fx.codes, ptr %t.N.532.Bits, i32 5, i32 1
  %code.17 = load ptr, ptr %code.17.p
  %wa.20 = ptrtoint ptr %fx.words.19 to i64
  %t.22.s = call i64 %code.17(ptr %t.N.532.Bits, i64 %t.21.s, i64 17, i64 %wa.20)
  %aborting.4 = call i1 @fx_aborting()
  br i1 %aborting.4, label %then.21, label %else.21
then.21:
  %wop.22.k = load i64, ptr %w.N.532
  %wop.22.r = icmp ne i64 %wop.22.k, 0
  br i1 %wop.22.r, label %wref.22, label %wend.22
wref.22:
  call void @fx_slot_drop(i64 %t.21.s, ptr %w.N.532)
  br label %wend.22
wend.22:
  %wop.23.k = load i64, ptr %w.N.532
  %wop.23.r = icmp ne i64 %wop.23.k, 0
  br i1 %wop.23.r, label %wref.23, label %wend.23
wref.23:
  call void @fx_slot_drop(i64 %t.22.s, ptr %w.N.532)
  br label %wend.23
wend.23:
  br label %join.21
else.21:
  %code.24.p = getelementptr inbounds %fx.codes, ptr %t.N.532.Bits, i32 2, i32 1
  %code.24 = load ptr, ptr %code.24.p
  %wa.27 = ptrtoint ptr %fx.words.26 to i64
  %t.23.s = call i64 %code.24(ptr %t.N.532.Bits, i64 %t.21.s, i64 %t.22.s, i64 %wa.27)
  %aborting.3 = call i1 @fx_aborting()
  br i1 %aborting.3, label %then.28, label %else.28
then.28:
  %wop.29.k = load i64, ptr %w.N.532
  %wop.29.r = icmp ne i64 %wop.29.k, 0
  br i1 %wop.29.r, label %wref.29, label %wend.29
wref.29:
  call void @fx_slot_drop(i64 %t.23.s, ptr %w.N.532)
  br label %wend.29
wend.29:
  br label %join.28
else.28:
  %wop.30.k = load i64, ptr %w.N.532
  %wop.30.r = icmp ne i64 %wop.30.k, 0
  br i1 %wop.30.r, label %wref.30, label %wend.30
wref.30:
  call void @fx_slot_dup(i64 %t.23.s, ptr %w.N.532)
  br label %wend.30
wend.30:
  %code.31.p = getelementptr inbounds %fx.codes, ptr %t.N.532.Bits, i32 4, i32 1
  %code.31 = load ptr, ptr %code.31.p
  %wa.34 = ptrtoint ptr %fx.words.33 to i64
  %t.24.s = call i64 %code.31(ptr %t.N.532.Bits, i64 %t.23.s, i64 5, i64 %wa.34)
  %aborting.2 = call i1 @fx_aborting()
  br i1 %aborting.2, label %then.35, label %else.35
then.35:
  %wop.36.k = load i64, ptr %w.N.532
  %wop.36.r = icmp ne i64 %wop.36.k, 0
  br i1 %wop.36.r, label %wref.36, label %wend.36
wref.36:
  call void @fx_slot_drop(i64 %t.23.s, ptr %w.N.532)
  br label %wend.36
wend.36:
  %wop.37.k = load i64, ptr %w.N.532
  %wop.37.r = icmp ne i64 %wop.37.k, 0
  br i1 %wop.37.r, label %wref.37, label %wend.37
wref.37:
  call void @fx_slot_drop(i64 %t.24.s, ptr %w.N.532)
  br label %wend.37
wend.37:
  br label %join.35
else.35:
  %code.38.p = getelementptr inbounds %fx.codes, ptr %t.N.532.Bits, i32 2, i32 1
  %code.38 = load ptr, ptr %code.38.p
  %t.25.s = call i64 %code.38(ptr %t.N.532.Bits, i64 %t.23.s, i64 %t.24.s, i64 %fx.result)
  ret i64 %t.25.s
join.35:
  %exit.2 = phi i64 [ 0, %wend.37 ]
  br label %join.28
join.28:
  %exit.3 = phi i64 [ 0, %wend.29 ], [ %exit.2, %join.35 ]
  br label %join.21
join.21:
  %exit.4 = phi i64 [ 0, %wend.23 ], [ %exit.3, %join.28 ]
  br label %join.14
join.14:
  %exit.5 = phi i64 [ 0, %wend.15 ], [ %exit.4, %join.21 ]
  br label %join.7
join.7:
  %exit.6 = phi i64 [ 0, %wend.9 ], [ %exit.5, %join.14 ]
  %ret.40.p = inttoptr i64 %fx.result to ptr
  %ret.40 = call i64 @fx_slot_copy(i64 %exit.6, ptr %w.N.532, ptr %ret.40.p)
  ret i64 %ret.40
}

define internal ptr @"fx_u_generate!0"(i64 %n.1) {
entry:
  br label %loop
loop:
  %t.211 = call ptr @"fx_u_Array of u32.tabulate@1:lambda.17"(i64 %n.1)
  ret ptr %t.211
}

define internal ptr @"fx_u_count[Array of u32]"(ptr %keys.287) {
entry:
  br label %loop
loop:
  %t.288 = call i64 @fx_array_len(ptr %keys.287)
  %t.290 = call ptr @"fx_u_zeros"()
  %t.310 = call ptr @"fx_u_fused.368#x[1:cell]"(i64 0, ptr %t.290, i64 %t.288, ptr %keys.287)
  ret ptr %t.310
}

define internal i32 @"fx_u_digest[Array of u32]!0"(ptr %bins.326) {
entry:
  br label %loop
loop:
  %t.339 = call i32 @"fx_u_fused.415"(i64 0, i32 0, i64 256, ptr %bins.326)
  ret i32 %t.339
}

define internal ptr @"fx_u_Array of u32.tabulate@1:lambda.17"(i64 %n.12) {
entry:
  br label %loop
loop:
  %a.14 = call ptr @fx_array_new(i64 %n.12, i64 4)
  %sp.41 = call ptr @llvm.stacksave.p0()
  %env.41 = alloca { ptr, i64, i64 }
  %env.41.0 = getelementptr inbounds { ptr, i64, i64 }, ptr %env.41, i32 0, i32 0
  store ptr %a.14, ptr %env.41.0
  %env.41.1 = getelementptr inbounds { ptr, i64, i64 }, ptr %env.41, i32 0, i32 1
  store i64 0, ptr %env.41.1
  %env.41.2 = getelementptr inbounds { ptr, i64, i64 }, ptr %env.41, i32 0, i32 2
  store i64 %n.12, ptr %env.41.2
  %r.15 = call ptr @fx_lanes(ptr %a.14, i64 0, i64 %n.12, ptr @fx_lane.41, ptr %env.41, ptr @fx_site.41)
  call void @llvm.stackrestore.p0(ptr %sp.41)
  ret ptr %r.15
}

define internal ptr @"fx_u_zeros"() {
entry:
  br label %loop
loop:
  %t.262 = call ptr @"fx_u_Array of u32.tabulate@1:lambda.259"(i64 256)
  ret ptr %t.262
}

define internal ptr @"fx_u_fused.368"(i64 %seed.369, ptr %acc.370, i64 %n.366, ptr %keys.367) {
entry:
  br label %loop
loop:
  %t.372 = icmp uge i64 %seed.369, %n.366
  br i1 %t.372, label %then.42, label %else.42
then.42:
  call void @fx_drop(ptr %keys.367)
  br label %join.42
else.42:
  %t.375 = add nuw i64 %seed.369, 1
  %t.378 = call i32 @fx_array_get_32(ptr %keys.367, i64 %seed.369)
  %t.379 = zext i32 %t.378 to i64
  %len.380 = call i64 @fx_array_len(ptr %acc.370)
  %in.381 = icmp ult i64 %t.379, %len.380
  br i1 %in.381, label %then.43, label %else.43
then.43:
  %elem.383 = call i32 @fx_array_get_32(ptr %acc.370, i64 %t.379)
  %pk.44.z = zext i32 %elem.383 to i64
  %pk.44 = shl i64 %pk.44.z, 8
  %up.45 = lshr i64 %pk.44, 8
  %f.450 = trunc i64 %up.45 to i32
  %t.389 = add i32 %f.450, 1
  %own.390 = call ptr @fx_array_own(ptr %acc.370, i64 4)
  call void @fx_array_put_32(ptr %own.390, i64 %t.379, i32 %t.389)
  %r.392 = call ptr @"fx_u_fused.368#x[1:cell]"(i64 %t.375, ptr %own.390, i64 %n.366, ptr %keys.367)
  br label %join.43
else.43:
  call void @fx_drop(ptr %acc.370)
  call void @fx_drop(ptr %keys.367)
  call void @fx_abort_arith(i64 13, i32 2, ptr @str.1)
  br label %join.43
join.43:
  %exit.7 = phi ptr [ %r.392, %then.43 ], [ null, %else.43 ]
  br label %join.42
join.42:
  %res.377 = phi ptr [ %acc.370, %then.42 ], [ %exit.7, %join.43 ]
  ret ptr %res.377
}

define internal i32 @"fx_u_fused.415"(i64 %seed.416.in, i32 %acc.417.in, i64 %n.413.in, ptr %bins.414.in) {
entry:
  br label %loop
loop:
  %seed.416 = phi i64 [ %seed.416.in, %entry ], [ %t.422, %else.46 ]
  %acc.417 = phi i32 [ %acc.417.in, %entry ], [ %t.427, %else.46 ]
  %n.413 = phi i64 [ %n.413.in, %entry ], [ %n.413, %else.46 ]
  %bins.414 = phi ptr [ %bins.414.in, %entry ], [ %bins.414, %else.46 ]
  %t.419 = icmp uge i64 %seed.416, %n.413
  br i1 %t.419, label %then.46, label %else.46
then.46:
  call void @fx_drop(ptr %bins.414)
  br label %join.46
else.46:
  %t.422 = add nuw i64 %seed.416, 1
  %t.425 = mul i32 %acc.417, -1640531535
  %t.426 = call i32 @fx_array_get_32(ptr %bins.414, i64 %seed.416)
  %t.427 = xor i32 %t.425, %t.426
  br label %loop
join.46:
  %res.424 = phi i32 [ %acc.417, %then.46 ]
  ret i32 %res.424
}

define internal ptr @"fx_u_Array of u32.tabulateLoop@3:lambda.17"(ptr noalias %a.2.in, i64 %i.3.in, i64 %n.4.in) {
entry:
  br label %loop
loop:
  %a.2 = phi ptr [ %a.2.in, %entry ], [ %a.2, %else.47 ]
  %i.3 = phi i64 [ %i.3.in, %entry ], [ %i.9, %else.47 ]
  %n.4 = phi i64 [ %n.4.in, %entry ], [ %n.4, %else.47 ]
  %done.6 = icmp uge i64 %i.3, %n.4
  br i1 %done.6, label %then.47, label %else.47
then.47:
  br label %join.47
else.47:
  %v.7 = call i32 @"fx_u_lambda.17@explicit"(i64 %i.3)
  call void @fx_array_put_32(ptr %a.2, i64 %i.3, i32 %v.7)
  %i.9 = add nuw i64 %i.3, 1
  br label %loop
join.47:
  %r.11 = phi ptr [ %a.2, %then.47 ]
  ret ptr %r.11
}

define internal ptr @"fx_u_Array of u32.tabulate@1:lambda.259"(i64 %n.12) {
entry:
  br label %loop
loop:
  %a.14 = call ptr @fx_array_new(i64 %n.12, i64 4)
  %sp.48 = call ptr @llvm.stacksave.p0()
  %env.48 = alloca { ptr, i64, i64 }
  %env.48.0 = getelementptr inbounds { ptr, i64, i64 }, ptr %env.48, i32 0, i32 0
  store ptr %a.14, ptr %env.48.0
  %env.48.1 = getelementptr inbounds { ptr, i64, i64 }, ptr %env.48, i32 0, i32 1
  store i64 0, ptr %env.48.1
  %env.48.2 = getelementptr inbounds { ptr, i64, i64 }, ptr %env.48, i32 0, i32 2
  store i64 %n.12, ptr %env.48.2
  %r.15 = call ptr @fx_lanes(ptr %a.14, i64 0, i64 %n.12, ptr @fx_lane.48, ptr %env.48, ptr @fx_site.48)
  call void @llvm.stackrestore.p0(ptr %sp.48)
  ret ptr %r.15
}

define internal i32 @"fx_u_lambda.17@explicit"(i64 %i.16) {
entry:
  br label %loop
loop:
  %t.207 = trunc i64 %i.16 to i32
  %t.208 = call i32 @"fx_u_key"(i32 %t.207)
  ret i32 %t.208
}

define internal ptr @"fx_u_Array of u32.tabulateLoop@3:lambda.259"(ptr noalias %a.2.in, i64 %i.3.in, i64 %n.4.in) {
entry:
  br label %loop
loop:
  %a.2 = phi ptr [ %a.2.in, %entry ], [ %a.2, %else.49 ]
  %i.3 = phi i64 [ %i.3.in, %entry ], [ %i.9, %else.49 ]
  %n.4 = phi i64 [ %n.4.in, %entry ], [ %n.4, %else.49 ]
  %done.6 = icmp uge i64 %i.3, %n.4
  br i1 %done.6, label %then.49, label %else.49
then.49:
  br label %join.49
else.49:
  %v.7 = call i32 @"fx_u_lambda.259@explicit"()
  call void @fx_array_put_32(ptr %a.2, i64 %i.3, i32 %v.7)
  %i.9 = add nuw i64 %i.3, 1
  br label %loop
join.49:
  %r.11 = phi ptr [ %a.2, %then.49 ]
  ret ptr %r.11
}

define internal i32 @"fx_u_key"(i32 %i.18) {
entry:
  br label %loop
loop:
  %t.201 = add i32 %i.18, 1
  %t.202 = mul i32 %t.201, -1640531535
  %t.203 = add i32 %t.202, 7
  %t.204 = call i32 @"fx_u_mix[u32]"(i32 %t.203)
  %t.205 = call i32 @"fx_u_mix[u32]"(i32 %t.204)
  %t.206 = and i32 %t.205, 255
  ret i32 %t.206
}

define internal i32 @"fx_u_lambda.259@explicit"() {
entry:
  br label %loop
loop:
  ret i32 0
}

define internal i32 @"fx_u_mix[u32]"(i32 %x.26) alwaysinline {
entry:
  br label %loop
loop:
  %t.153 = shl i32 %x.26, 13
  %t.154 = xor i32 %x.26, %t.153
  %t.185 = lshr i32 %t.154, 17
  %t.186 = xor i32 %t.154, %t.185
  %t.193 = shl i32 %t.186, 5
  %t.194 = xor i32 %t.186, %t.193
  ret i32 %t.194
}

define internal ptr @"fx_u_fused.368#x[1:cell]"(i64 %seed.369.in, ptr %acc.370.in, i64 %n.366.in, ptr %keys.367.in) {
entry:
  br label %loop
loop:
  %seed.369 = phi i64 [ %seed.369.in, %entry ], [ %t.375, %then.51 ]
  %acc.370 = phi ptr [ %acc.370.in, %entry ], [ %own.390, %then.51 ]
  %n.366 = phi i64 [ %n.366.in, %entry ], [ %n.366, %then.51 ]
  %keys.367 = phi ptr [ %keys.367.in, %entry ], [ %keys.367, %then.51 ]
  %t.372 = icmp uge i64 %seed.369, %n.366
  br i1 %t.372, label %then.50, label %else.50
then.50:
  call void @fx_drop(ptr %keys.367)
  br label %join.50
else.50:
  %t.375 = add nuw i64 %seed.369, 1
  %t.378 = call i32 @fx_array_get_32(ptr %keys.367, i64 %seed.369)
  %t.379 = zext i32 %t.378 to i64
  %len.380 = call i64 @fx_array_len(ptr %acc.370)
  %in.381 = icmp ult i64 %t.379, %len.380
  br i1 %in.381, label %then.51, label %else.51
then.51:
  %elem.383 = call i32 @fx_array_get_32(ptr %acc.370, i64 %t.379)
  %pk.52.z = zext i32 %elem.383 to i64
  %pk.52 = shl i64 %pk.52.z, 8
  %up.53 = lshr i64 %pk.52, 8
  %f.450 = trunc i64 %up.53 to i32
  %t.389 = add i32 %f.450, 1
  %own.390 = call ptr @fx_array_alone(ptr %acc.370, i64 4)
  call void @fx_array_put_32(ptr %own.390, i64 %t.379, i32 %t.389)
  br label %loop
else.51:
  call void @fx_drop(ptr %acc.370)
  call void @fx_drop(ptr %keys.367)
  call void @fx_abort_arith(i64 13, i32 2, ptr @str.1)
  br label %join.51
join.51:
  %exit.8 = phi ptr [ null, %else.51 ]
  br label %join.50
join.50:
  %res.377 = phi ptr [ %acc.370, %then.50 ], [ %exit.8, %join.51 ]
  ret ptr %res.377
}

declare i32 @main()
@llvm.used = appending global [1 x ptr] [ptr @main], section "llvm.metadata"
