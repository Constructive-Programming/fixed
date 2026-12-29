; fx.flat
%fx.codes = type { ptr, ptr }
%fx.witness = type { i64, ptr, ptr, ptr, i64, ptr, [6 x i64] }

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
declare ptr @fx_read_line(i64)
declare i1 @fx_aborting()
declare i64 @fx_parse_int(ptr, i32, i32)
declare i1 @fx_parse_ok()
declare i1 @fx_parse_out_of_range()
declare ptr @fx_show_u64(i64)
declare void @fx_print_line(ptr)
declare ptr @fx_w_data(i64, i64, ptr, i64)
@fx_w_bool = external constant %fx.witness
declare void @fx_unreachable()
@fx_w_imm8 = external constant %fx.witness
declare i64 @llvm.cttz.i64(i64, i1)

define i8 @"fx_u_main"() {
entry:
  br label %loop
loop:
  %t.17 = call ptr @fx_read_line(i64 87)
  %aborting.1 = call i1 @fx_aborting()
  br i1 %aborting.1, label %then.1, label %else.1
then.1:
  call void @fx_drop(ptr %t.17)
  br label %join.1
else.1:
  %raw.3797 = call i64 @fx_parse_int(ptr %t.17, i32 64, i32 0)
  call void @fx_drop(ptr %t.17)
  %ok.19 = call i1 @fx_parse_ok()
  br i1 %ok.19, label %then.2, label %else.2
then.2:
  %words.w1.0.i0 = insertvalue { i64, i64 } poison, i64 0, 0
  %words.w1.0 = insertvalue { i64, i64 } %words.w1.0.i0, i64 %raw.3797, 1
  br label %join.2
else.2:
  %range.22 = call i1 @fx_parse_out_of_range()
  br i1 %range.22, label %then.4, label %else.4
then.4:
  br label %join.4
else.4:
  br label %join.4
join.4:
  %perr.23 = phi i64 [ 1, %then.4 ], [ 0, %else.4 ]
  %words.w2.0.i0 = insertvalue { i64, i64 } poison, i64 1, 0
  %words.w2.0 = insertvalue { i64, i64 } %words.w2.0.i0, i64 %perr.23, 1
  br label %join.2
join.2:
  %t.26.all = phi { i64, i64 } [ %words.w1.0, %then.2 ], [ %words.w2.0, %join.4 ]
  %t.26.0 = extractvalue { i64, i64 } %t.26.all, 0
  %t.26.1 = extractvalue { i64, i64 } %t.26.all, 1
  %t.35 = call i64 @"fx_u_Parsed of u64.fold[u64]@2:lambda.28,3:lambda.32"(i64 %t.26.0, i64 %t.26.1)
  %t.3792 = urem i64 %t.35, 10
  %t.3793 = udiv i64 %t.35, 10
  %t.3794 = call i64 @"fx_u_run"(i64 %t.3792, i64 %t.3793)
  %s.3795 = call ptr @fx_show_u64(i64 %t.3794)
  call void @fx_print_line(ptr %s.3795)
  call void @fx_drop(ptr %s.3795)
  br label %join.1
join.1:
  %exit.1 = phi i8 [ 0, %then.1 ], [ 0, %join.2 ]
  ret i8 0
}

define internal i64 @"fx_u_Parsed of A.fold[R]"(ptr %w.A.147, ptr %w.R, i64 %x.1, ptr %onOk.2, ptr %onErr.3, i64 %fx.result) {
entry:
  %fx.words.5 = alloca [4 x i64]
  %fx.words.16 = alloca [8 x i64]
  %fx.words.22 = alloca [8 x i64]
  br label %loop
loop:
  %list.7 = getelementptr inbounds i64, ptr %fx.words.5, i64 0
  store i64 1, ptr %list.7
  %wd.8 = ptrtoint ptr %w.A.147 to i64
  %list.9 = getelementptr inbounds i64, ptr %fx.words.5, i64 1
  store i64 %wd.8, ptr %list.9
  %list.11 = getelementptr inbounds i64, ptr %fx.words.5, i64 2
  store i64 1, ptr %list.11
  %wd.12 = ptrtoint ptr @fx_w_bool to i64
  %list.13 = getelementptr inbounds i64, ptr %fx.words.5, i64 3
  store i64 %wd.12, ptr %list.13
  %w.of.1 = call ptr @fx_w_data(i64 4, i64 2, ptr %fx.words.5, i64 4)
  %tag.14 = call i32 @fx_data_tag(i64 %x.1, ptr %w.of.1)
  switch i32 %tag.14, label %case.14.1 [ i32 0, label %case.14.0 ]
case.14.0:
  call void @fx_drop(ptr %onErr.3)
  %f.4.s = call i64 @fx_data_get(i64 %x.1, ptr %w.of.1, i64 0, i64 0, ptr %fx.words.16)
  %wop.19.k = load i64, ptr %w.of.1
  %wop.19.r = icmp ne i64 %wop.19.k, 0
  br i1 %wop.19.r, label %wref.19, label %wend.19
wref.19:
  call void @fx_slot_drop(i64 %x.1, ptr %w.of.1)
  br label %wend.19
wend.19:
  call void @fx_unreachable()
  unreachable
dead.20:
  br label %join.14
case.14.1:
  call void @fx_drop(ptr %onOk.2)
  %f.6.s = call i64 @fx_data_get(i64 %x.1, ptr %w.of.1, i64 1, i64 0, ptr %fx.words.22)
  %wop.25.k = load i64, ptr %w.of.1
  %wop.25.r = icmp ne i64 %wop.25.k, 0
  br i1 %wop.25.r, label %wref.25, label %wend.25
wref.25:
  call void @fx_slot_drop(i64 %x.1, ptr %w.of.1)
  br label %wend.25
wend.25:
  call void @fx_unreachable()
  unreachable
dead.26:
  br label %join.14
join.14:
  %res.8 = phi i64 [ poison, %dead.20 ], [ poison, %dead.26 ]
  %ret.27.p = inttoptr i64 %fx.result to ptr
  %ret.27 = call i64 @fx_slot_copy(i64 %res.8, ptr %w.R, ptr %ret.27.p)
  ret i64 %ret.27
}

define internal i64 @"fx_u_foldWord"(ptr %w.N.534, ptr %t.N.534.BitComposition, i64 %x.3679) {
entry:
  br label %loop
loop:
  %closure.3688 = call ptr @fx_alloc(i32 0, i32 0, i64 16)
  %st.28 = getelementptr inbounds i8, ptr %closure.3688, i64 16
  %wd.29 = ptrtoint ptr %w.N.534 to i64
  store i64 %wd.29, ptr %st.28
  %st.30 = getelementptr inbounds i8, ptr %closure.3688, i64 24
  %wd.31 = ptrtoint ptr %t.N.534.BitComposition to i64
  store i64 %wd.31, ptr %st.30
  %code.32.p = getelementptr inbounds %fx.codes, ptr %t.N.534.BitComposition, i32 4, i32 1
  %code.32 = load ptr, ptr %code.32.p
  %wd.33.0 = ptrtoint ptr @fx_w_imm8 to i64
  %wd.33.3 = ptrtoint ptr %closure.3688 to i64
  %t.3689.s = call i64 %code.32(ptr %t.N.534.BitComposition, i64 %wd.33.0, i64 %x.3679, i64 0, i64 %wd.33.3, i64 0)
  ret i64 %t.3689.s
}

define internal i64 @"fx_u_Parsed of u64.fold[u64]@2:lambda.28,3:lambda.32"(i64 %x.9.0, i64 %x.9.1) {
entry:
  br label %loop
loop:
  %tagb.34 = trunc i64 %x.9.0 to i8
  %tag.34 = zext i8 %tagb.34 to i32
  switch i32 %tag.34, label %case.34.1 [ i32 0, label %case.34.0 ]
case.34.0:
  %r.13 = call i64 @"fx_u_lambda.28@explicit"(i64 %x.9.1)
  br label %join.34
case.34.1:
  %r.15 = call i64 @"fx_u_lambda.32@explicit"()
  br label %join.34
join.34:
  %res.16 = phi i64 [ %r.13, %case.34.0 ], [ %r.15, %case.34.1 ]
  ret i64 %res.16
}

define internal i64 @"fx_u_run"(i64 %mode.36, i64 %n.37) {
entry:
  br label %loop
loop:
  %t.3790.all = call { i64, i64 } @"fx_u_fused.3802"(i64 0, i64 2463534242, i64 0, i64 %n.37, i64 %mode.36)
  %t.3790.0 = extractvalue { i64, i64 } %t.3790.all, 0
  %t.3790.1 = extractvalue { i64, i64 } %t.3790.all, 1
  ret i64 %t.3790.1
}

define internal i64 @"fx_u_lambda.28@explicit"(i64 %v.27) {
entry:
  br label %loop
loop:
  ret i64 %v.27
}

define internal i64 @"fx_u_lambda.32@explicit"() {
entry:
  br label %loop
loop:
  ret i64 0
}

define internal { i64, i64 } @"fx_u_fused.3802"(i64 %seed.3803.in, i64 %acc.3804.0.in, i64 %acc.3804.1.in, i64 %n.3800.in, i64 %mode.3801.in) {
entry:
  br label %loop
loop:
  %seed.3803 = phi i64 [ %seed.3803.in, %entry ], [ %t.3809, %join.37 ]
  %acc.3804.0 = phi i64 [ %acc.3804.0.in, %entry ], [ %t.3814, %join.37 ]
  %acc.3804.1 = phi i64 [ %acc.3804.1.in, %entry ], [ %t.3820, %join.37 ]
  %n.3800 = phi i64 [ %n.3800.in, %entry ], [ %n.3800, %join.37 ]
  %mode.3801 = phi i64 [ %mode.3801.in, %entry ], [ %mode.3801, %join.37 ]
  %t.3806 = icmp uge i64 %seed.3803, %n.3800
  br i1 %t.3806, label %then.36, label %else.36
then.36:
  %words.w4.0.i0 = insertvalue { i64, i64 } poison, i64 %acc.3804.0, 0
  %words.w4.0 = insertvalue { i64, i64 } %words.w4.0.i0, i64 %acc.3804.1, 1
  br label %join.36
else.36:
  %t.3809 = add nuw i64 %seed.3803, 1
  %t.3814 = call i64 @"fx_u_nextWord"(i64 %acc.3804.0)
  %t.3815 = icmp eq i64 %mode.3801, 0
  br i1 %t.3815, label %then.37, label %else.37
then.37:
  %t.3817 = call i64 @"fx_u_sparseWord"(i64 %t.3814)
  br label %join.37
else.37:
  %t.3818 = call i64 @"fx_u_denseWord"(i64 %t.3814)
  br label %join.37
join.37:
  %t.3816 = phi i64 [ %t.3817, %then.37 ], [ %t.3818, %else.37 ]
  %t.3819 = call i64 @"fx_u_foldWord[u64]"(i64 %t.3816)
  %t.3820 = add i64 %acc.3804.1, %t.3819
  br label %loop
join.36:
  %res.3811.all = phi { i64, i64 } [ %words.w4.0, %then.36 ]
  ret { i64, i64 } %res.3811.all
}

define internal i64 @"fx_u_nextWord"(i64 %s.87) {
entry:
  br label %loop
loop:
  %t.214 = shl i64 %s.87, 13
  %t.215 = xor i64 %s.87, %t.214
  %t.246 = lshr i64 %t.215, 7
  %t.247 = xor i64 %t.215, %t.246
  %t.254 = shl i64 %t.247, 17
  %t.255 = xor i64 %t.247, %t.254
  ret i64 %t.255
}

define internal i64 @"fx_u_sparseWord"(i64 %s.258) alwaysinline {
entry:
  br label %loop
loop:
  %t.1964 = and i64 %s.258, 63
  %t.3243 = lshr i64 %s.258, 6
  %t.3244 = and i64 %t.3243, 63
  %t.3563 = lshr i64 %s.258, 12
  %t.3564 = and i64 %t.3563, 63
  %sh.in.38 = icmp ult i64 %t.1964, 64
  %sh.d64.38 = select i1 %sh.in.38, i64 %t.1964, i64 0
  %sh.v.38 = shl i64 1, %sh.d64.38
  %t.3656 = select i1 %sh.in.38, i64 %sh.v.38, i64 0
  %sh.in.39 = icmp ult i64 %t.3244, 64
  %sh.d64.39 = select i1 %sh.in.39, i64 %t.3244, i64 0
  %sh.v.39 = shl i64 1, %sh.d64.39
  %t.3663 = select i1 %sh.in.39, i64 %sh.v.39, i64 0
  %t.3664 = or i64 %t.3656, %t.3663
  %sh.in.40 = icmp ult i64 %t.3564, 64
  %sh.d64.40 = select i1 %sh.in.40, i64 %t.3564, i64 0
  %sh.v.40 = shl i64 1, %sh.d64.40
  %t.3667 = select i1 %sh.in.40, i64 %sh.v.40, i64 0
  %t.3668 = or i64 %t.3664, %t.3667
  ret i64 %t.3668
}

define internal i64 @"fx_u_denseWord"(i64 %s.3670) {
entry:
  br label %loop
loop:
  %t.3675 = call i64 @"fx_u_sparseWord"(i64 %s.3670)
  %t.3676 = xor i64 -1, %t.3675
  ret i64 %t.3676
}

define internal i64 @"fx_u_foldWord[u64]"(i64 %x.3746) {
entry:
  br label %loop
loop:
  %t.3784 = call i64 @"fx_u_u64 satisfies BitComposition: foldSetBits[u64][()]@2:lambda.3774"(i64 %x.3746, i64 0)
  ret i64 %t.3784
}

define internal i64 @"fx_u_u64 satisfies BitComposition: foldSetBits[u64][()]@2:lambda.3774"(i64 %self.3747, i64 %init.3748) {
entry:
  br label %loop
loop:
  %t.3771 = call i64 @"fx_u_fused.3843@3:lambda.3774"(i64 64, i64 %self.3747, i64 %init.3748)
  ret i64 %t.3771
}

define internal i64 @"fx_u_fused.3843@3:lambda.3774"(i64 %lim.3846.in, i64 %seed.3844.in, i64 %acc.3845.in) {
entry:
  br label %loop
loop:
  %lim.3846 = phi i64 [ %lim.3846.in, %entry ], [ %rem.3848, %else.42 ]
  %seed.3844 = phi i64 [ %seed.3844.in, %entry ], [ %t.3855, %else.42 ]
  %acc.3845 = phi i64 [ %acc.3845.in, %entry ], [ %v.3858, %else.42 ]
  %done.3849 = icmp eq i64 %lim.3846, 0
  br i1 %done.3849, label %then.41, label %else.41
then.41:
  br label %join.41
else.41:
  %rem.3848 = sub nuw i64 %lim.3846, 1
  %t.3850 = icmp eq i64 %seed.3844, 0
  br i1 %t.3850, label %then.42, label %else.42
then.42:
  br label %join.42
else.42:
  %t.3853 = sub i64 0, %seed.3844
  %t.3854 = and i64 %seed.3844, %t.3853
  %t.3855 = xor i64 %seed.3844, %t.3854
  %v.3858 = call i64 @"fx_u_lambda.3774@explicit"(i64 %acc.3845, i64 %t.3854)
  br label %loop
join.42:
  %res.3857 = phi i64 [ %acc.3845, %then.42 ]
  br label %join.41
join.41:
  %r.3860 = phi i64 [ %acc.3845, %then.41 ], [ %res.3857, %join.42 ]
  ret i64 %r.3860
}

define internal i64 @"fx_u_lambda.3774@explicit"(i64 %acc.3772, i64 %bit.3773) {
entry:
  br label %loop
loop:
  %t.3775 = mul i64 %acc.3772, 31
  %t.3779 = call i64 @llvm.cttz.i64(i64 %bit.3773, i1 false)
  %t.3780 = add i64 %t.3775, %t.3779
  %t.3781 = add i64 %t.3780, 1
  ret i64 %t.3781
}

declare i32 @main()
@llvm.used = appending global [1 x ptr] [ptr @main], section "llvm.metadata"
