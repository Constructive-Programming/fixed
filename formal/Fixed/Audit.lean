import Fixed.Induction
import Fixed.Examples
import Fixed.Indexed.Examples
import Fixed.Memory.Examples
import Fixed.Memory.Heap.Examples
import Fixed.Memory.Graph.Examples
import Fixed.Memory.Graph.RcExamples
import Fixed.Memory.Resource.Examples
import Fixed.Memory.Resource.LoweringExamples
import Fixed.Memory.Resource.ErasureExamples
import Fixed.Memory.Resource.ProgressExamples
import Fixed.Memory.Runtime.Examples
import Fixed.Memory.Runtime.Lanes
import Fixed.Memory.Runtime.Gifts
import Fixed.Memory.Runtime.Keeps
import Fixed.Memory.Runtime.Splice
import Fixed.Memory.Runtime.Borrow
import Fixed.Memory.Runtime.Framed
import Fixed.Memory.Runtime.Spare
import Fixed.Memory.Runtime.Results
import Fixed.Memory.Runtime.Lent
import Fixed.Layout
import Fixed.LocalClause
import Fixed.Spines
import Fixed.Address
import Fixed.Memory.Runtime.Flat
import Fixed.Memory.Runtime.Continuation
import Fixed.Continuation
import Fixed.Handlers
import Fixed.Memory.Runtime.Arrays
import Fixed.Memory.Runtime.Ends
import Fixed.Parallel
import Fixed.Concurrent
import Fixed.Derived
import Fixed.Derivation
import Fixed.Facts
import Fixed.Divergence
import Fixed.Reduce
import Fixed.RecursiveInline
import Fixed.FirstStep
import Fixed.BitOps
import Fixed.Measure
import Fixed.Packages

/-- info: 'Fixed.soundness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.soundness
/-- info: 'Fixed.consistency' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.consistency
/-- info: 'Fixed.infer_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.infer_iff
/-- info: 'Fixed.accepted_safe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.accepted_safe
/-- info: 'Fixed.rejects_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.rejects_empty
/-- info: 'Fixed.Indexed.inst_typing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Indexed.inst_typing
/-- info: 'Fixed.Indexed.accepted_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Indexed.accepted_safe
/-- info: 'Fixed.Indexed.link_strip' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Indexed.link_strip
/-- info: 'Fixed.Memory.Resource.indexed_runChecked_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.indexed_runChecked_good
/-- info: 'Fixed.Quantity.mul_add' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Quantity.mul_add
/-- info: 'Fixed.Quantity.mul_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Quantity.mul_mono

/-- info: 'Fixed.Memory.execute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.execute_iff

/-- info: 'Fixed.Memory.accepted_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.accepted_preserves

/-- info: 'Fixed.Memory.reset_lookup_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.reset_lookup_iff

/-- info: 'Fixed.Memory.reset_no_dangling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.reset_no_dangling

/-- info: 'Fixed.Memory.accepted_no_dangling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.accepted_no_dangling

/-- info: 'Fixed.Memory.run_absent_stays_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.run_absent_stays_absent

/-- info: 'Fixed.Memory.Heap.execute_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.execute_iff

/-- info: 'Fixed.Memory.Heap.accepted_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.accepted_preserves

/-- info: 'Fixed.Memory.Heap.accepted_no_dangling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.accepted_no_dangling

/-- info: 'Fixed.Memory.Heap.reset_borrow_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.reset_borrow_live

/-- info: 'Fixed.Memory.Heap.drop_live_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.drop_live_iff

/-- info: 'Fixed.Memory.Heap.reset_live_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.reset_live_iff

/-- info: 'Fixed.Memory.Heap.reset_exactly_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.reset_exactly_once

/-- info: 'Fixed.Memory.Heap.transfer_dropList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.transfer_dropList

/-- info: 'Fixed.Memory.Heap.addOwner_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.addOwner_count

/-- info: 'Fixed.Memory.Heap.transfer_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.transfer_count

/-- info: 'Fixed.Memory.Heap.borrow_count' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.borrow_count

/-- info: 'Fixed.Memory.Heap.drop_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.drop_count

/-- info: 'Fixed.Memory.Heap.collect_balance' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.collect_balance

/-- info: 'Fixed.Memory.Heap.no_double_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.no_double_release

/-- info: 'Fixed.Memory.Heap.run_heap_absent_stays_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Heap.run_heap_absent_stays_absent

/-- info: 'Fixed.Memory.Combined.execute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Combined.execute_iff

/-- info: 'Fixed.Memory.Combined.accepted_no_dangling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Combined.accepted_no_dangling

/-- info: 'Fixed.Memory.Graph.release_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Graph.release_total

/-- info: 'Fixed.Memory.Graph.execute_drop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Graph.execute_drop_iff

/-- info: 'Fixed.Memory.Graph.accepted_no_dangling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Graph.accepted_no_dangling

/-- info: 'Fixed.Memory.Graph.Rc.alloc_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Graph.Rc.alloc_valid

/-- info: 'Fixed.Memory.Graph.Rc.accepted_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Graph.Rc.accepted_refines

/-- info: 'Fixed.Memory.Graph.Rc.accepted_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Graph.Rc.accepted_release

/-- info: 'Fixed.Memory.Graph.Rc.accepted_no_dangling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Graph.Rc.accepted_no_dangling

/-- info: 'Fixed.Memory.Resource.executeStep_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.executeStep_config

/-- info: 'Fixed.Memory.Resource.runSteps_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.runSteps_config

/-- info: 'Fixed.Memory.Resource.executeStep_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.executeStep_erasure

/-- info: 'Fixed.Memory.Resource.runSteps_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.runSteps_erasure

/-- info: 'Fixed.Memory.Resource.ofCore_runSteps_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.ofCore_runSteps_config

/-- info: 'Fixed.Memory.Resource.lower_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.lower_sound

/-- info: 'Fixed.Memory.Resource.lower_runSteps_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.lower_runSteps_config

/-- info: 'Fixed.Memory.Resource.lower_runSteps_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.lower_runSteps_erasure

/-- info: 'Fixed.Memory.Resource.eraseLower_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.eraseLower_sound

/-- info: 'Fixed.Memory.Resource.eraseLower_runSteps_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.eraseLower_runSteps_erasure

/-- info: 'Fixed.Memory.Resource.executeStep_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.executeStep_progress

/-- info: 'Fixed.Memory.Resource.runChecked_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.runChecked_good

/-- info: 'Fixed.Memory.Resource.runChecked_ne_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Resource.runChecked_ne_rejected

/-- info: 'Fixed.Memory.Runtime.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.step_ok

/-- info: 'Fixed.Memory.Runtime.exec_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.exec_good

/-- info: 'Fixed.Memory.Runtime.exec_no_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.exec_no_leak

/-- info: 'Fixed.Memory.Runtime.stacks_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.stacks_enough

/-- info: 'Fixed.Memory.Runtime.pop_is_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.pop_is_reset

/-- info: 'Fixed.Memory.Runtime.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.run_ok

/-- info: 'Fixed.Memory.Runtime.dests_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.dests_apart

/-- info: 'Fixed.Memory.Runtime.loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.loop_ok

/-- info: 'Fixed.Memory.Runtime.two_stacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.two_stacks

/-- info: 'Fixed.Memory.Runtime.loop_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.loop_one

/-- info: 'Fixed.Memory.Runtime.abort_drop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.abort_drop_ok

/-- info: 'Fixed.Memory.Runtime.unmarked_drop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.unmarked_drop_ok

/-- info: 'Fixed.Memory.Runtime.exclusive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.exclusive_iff

/-- info: 'Fixed.Memory.Runtime.reset_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.reset_ok

/-- info: 'Fixed.Memory.Runtime.Abort.total_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Abort.total_sound

/-- info: 'Fixed.Memory.Runtime.Failure.cleanup_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Failure.cleanup_all

/-- info: 'Fixed.Memory.Runtime.Failure.attach_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Failure.attach_holds

/-- info: 'Fixed.Memory.Runtime.Failure.cleanup_attempts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Failure.cleanup_attempts

/-- info: 'Fixed.Memory.Runtime.Failure.cleanup_primary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Failure.cleanup_primary

/-- info: 'Fixed.Memory.Runtime.step_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.step_within

/-- info: 'Fixed.Memory.Runtime.Fork.start_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.start_ok

/-- info: 'Fixed.Memory.Runtime.Fork.Ok.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.Ok.step

/-- info: 'Fixed.Memory.Runtime.Fork.exec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.exec_ok

/-- info: 'Fixed.Memory.Runtime.Fork.Ok.alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.Ok.alone

/-- info: 'Fixed.Memory.Runtime.Fork.join_good' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.join_good

/-- info: 'Fixed.Memory.Runtime.Fork.stop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.stop_ok

/-- info: 'Fixed.Memory.Runtime.Fork.sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.sides

/-- info: 'Fixed.Memory.Runtime.join_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.join_on

/-- info: 'Fixed.Memory.Runtime.join_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.join_reset

/-- info: 'Fixed.Memory.Runtime.join_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.join_run

/-- info: 'Fixed.Memory.Runtime.link_reset' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.link_reset

/-- info: 'Fixed.Memory.Runtime.link_chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.link_chunks

/-- info: 'Fixed.Memory.Runtime.reset_chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.reset_chunks

/-- info: 'Fixed.Memory.Runtime.Fork.runtime_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.runtime_no

/-- info: 'Fixed.Memory.Runtime.Fork.runtime_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.runtime_ok

/-- info: 'Fixed.Memory.Runtime.give_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.give_ok

/-- info: 'Fixed.Memory.Runtime.Fork.Ok.unseen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.Ok.unseen

/-- info: 'Fixed.Memory.Runtime.Fork.keep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.keep_ok

/-- info: 'Fixed.Memory.Runtime.Fork.take_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.take_back

/-- info: 'Fixed.Memory.Runtime.Fork.Ok.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.Ok.keep

/-- info: 'Fixed.Memory.Runtime.Fork.Ok.keep_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.Ok.keep_step

/-- info: 'Fixed.Memory.Runtime.Fork.run_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Fork.run_join

/-- info: 'Fixed.Memory.Runtime.release_gain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.release_gain

/-- info: 'Fixed.Memory.Runtime.held_live' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.held_live

/-- info: 'Fixed.Memory.Runtime.part_lend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.part_lend

/-- info: 'Fixed.Memory.Runtime.runtime_lend' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.runtime_lend

/-- info: 'Fixed.Parallel.same_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Parallel.same_result

/-- info: 'Fixed.Parallel.par_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Parallel.par_same

/-- info: 'Fixed.Concurrent.quiet_unique' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Concurrent.quiet_unique

/-- info: 'Fixed.Concurrent.race_differs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Concurrent.race_differs

/-- info: 'Fixed.Concurrent.leftFirst_ends' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Concurrent.leftFirst_ends

/-- info: 'Fixed.Facts.remove_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Facts.remove_ok

/-- info: 'Fixed.Facts.false_premise' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Facts.false_premise

/-- info: 'Fixed.Facts.after_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Facts.after_ok

/-- info: 'Fixed.Facts.lanes_same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Facts.lanes_same

/-- info: 'Fixed.Facts.in_order_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Facts.in_order_right

/-- info: 'Fixed.Facts.lanes_wrong' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Facts.lanes_wrong

/-- info: 'Fixed.Facts.repeated_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Facts.repeated_ok

/-- info: 'Fixed.Divergence.lanes_partial' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Divergence.lanes_partial

/-- info: 'Fixed.Divergence.lanes_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Divergence.lanes_same

/-- info: 'Fixed.Divergence.lanes_hang' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Divergence.lanes_hang

/-- info: 'Fixed.Divergence.fixed_point' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Divergence.fixed_point

/-- info: 'Fixed.Divergence.no_self_data' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Divergence.no_self_data

/-- info: 'Fixed.Reduce.call_same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Reduce.call_same

/-- info: 'Fixed.Reduce.linear_loop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Reduce.linear_loop

/-- info: 'Fixed.Reduce.assoc_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Reduce.assoc_total

/-- info: 'Fixed.Reduce.assoc_unsigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Reduce.assoc_unsigned

/-- info: 'Fixed.Reduce.signed_differs' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Reduce.signed_differs

/-- info: 'Fixed.Reduce.product_differs' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Reduce.product_differs

/-- info: 'Fixed.Reduce.call_pick' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Reduce.call_pick

/-- info: 'Fixed.Reduce.order_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Reduce.order_key

/-- info: 'Fixed.Reduce.last_differs' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Reduce.last_differs

/-- info: 'Fixed.Reduce.linear_first' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Reduce.linear_first

/-- info: 'Fixed.Reduce.call_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Reduce.call_first

/-- info: 'Fixed.Measure.remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Measure.remove

/-- info: 'Fixed.Measure.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Measure.finite

/-- info: 'Fixed.Measure.spin_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Measure.spin_ends

/-- info: 'Fixed.Measure.wrap_spins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Measure.wrap_spins

/-- info: 'Fixed.Measure.resets' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Measure.resets

/-- info: 'Fixed.Measure.fill_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Measure.fill_ends

/-- info: 'Fixed.Measure.kids_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Measure.kids_end

/-- info: 'Fixed.Measure.quick_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Measure.quick_ends

/-- info: 'Fixed.Measure.fold_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Measure.fold_tree

/-- info: 'Fixed.Packages.export_needs_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Packages.export_needs_witness

/-- info: 'Fixed.Packages.at_instance' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Packages.at_instance

/-- info: 'Fixed.Packages.all_released' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Packages.all_released

/-- info: 'Fixed.Facts.same_value' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Facts.same_value

/-- info: 'Fixed.Facts.lanes_after' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Facts.lanes_after

/-- info: 'Fixed.Facts.ahead_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Facts.ahead_ok

/-- info: 'Fixed.Derived.fold_knows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Derived.fold_knows

/-- info: 'Fixed.Derived.map_keeps' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Derived.map_keeps

/-- info: 'Fixed.Derivation.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Derivation.laws

/-- info: 'Fixed.Derivation.sameField_laws' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Derivation.sameField_laws

/-- info: 'Fixed.Derivation.same_fields' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Derivation.same_fields

/-- info: 'Fixed.Derivation.differ_joins' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Derivation.differ_joins

/-- info: 'Fixed.Derivation.orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Derivation.orders

/-- info: 'Fixed.Derivation.orderField_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Derivation.orderField_laws

/-- info: 'Fixed.Derivation.agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Derivation.agree

/-- info: 'Fixed.Derivation.ord_laws' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Derivation.ord_laws

/-- info: 'Fixed.Derivation.array_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Derivation.array_laws

/-- info: 'Fixed.Derivation.array_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Derivation.array_orders

/-- info: 'Fixed.Derivation.same_by_position' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Derivation.same_by_position

/-- info: 'Fixed.Derivation.compare_by_position' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Derivation.compare_by_position

/-- info: 'Fixed.Layout.size_subst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Layout.size_subst

/-- info: 'Fixed.Layout.wrapper_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.wrapper_free

/-- info: 'Fixed.Layout.size_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.size_small

/-- info: 'Fixed.Layout.stored_alone' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Fixed.Layout.stored_alone

/-- info: 'Fixed.Layout.stored_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.stored_fits

/-- info: 'Fixed.Layout.stored_in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.stored_in_place

/-- info: 'Fixed.Layout.read_field' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Fixed.Layout.read_field

/-- info: 'Fixed.Layout.jump_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.jump_ok

/-- info: 'Fixed.Memory.Runtime.cell_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.cell_map

/-- info: 'Fixed.Memory.Runtime.share_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.share_ok

/-- info: 'Fixed.Memory.Runtime.unshare_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.unshare_ok

/-- info: 'Fixed.Memory.Runtime.build_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.build_ok

/-- info: 'Fixed.Memory.Runtime.refill_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.refill_ok

/-- info: 'Fixed.Layout.place_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.place_ok

/-- info: 'Fixed.Layout.read_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.read_full

/-- info: 'Fixed.Layout.read_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Layout.read_empty

/-- info: 'Fixed.Layout.locate_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.locate_number

/-- info: 'Fixed.Layout.full_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.full_avoids

/-- info: 'Fixed.Layout.empty_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.empty_avoids

/-- info: 'Fixed.Layout.count_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Layout.count_fits

/-- info: 'Fixed.Memory.Runtime.mark_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.mark_ok

/-- info: 'Fixed.Memory.Runtime.written_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.written_map

/-- info: 'Fixed.Memory.Runtime.written_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.written_read

/-- info: 'Fixed.Memory.Runtime.array_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.array_map

/-- info: 'Fixed.Memory.Runtime.array_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.array_bit

/-- info: 'Fixed.Memory.Runtime.new_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.new_ok

/-- info: 'Fixed.Memory.Runtime.read_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.read_ok

/-- info: 'Fixed.Memory.Runtime.write_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.write_ok

/-- info: 'Fixed.Memory.Runtime.write_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.write_acyclic

/-- info: 'Fixed.Memory.Runtime.part_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.part_elements

/-- info: 'Fixed.Memory.Runtime.part_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.part_ok

/-- info: 'Fixed.Address.address_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Address.address_ok

/-- info: 'Fixed.Induction.by_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Induction.by_parts

/-- info: 'Fixed.Induction.by_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Induction.by_below

/-- info: 'Fixed.Induction.by_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Induction.by_above

/-- info: 'Fixed.Induction.by_order' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Fixed.Induction.by_order

/-- info: 'Fixed.Induction.passed' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Induction.passed
/-- info: 'Fixed.Continuation.tail_resume_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Continuation.tail_resume_equiv

/-- info: 'Fixed.Continuation.bubble_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Continuation.bubble_equiv

/-- info: 'Fixed.Continuation.multishot_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Continuation.multishot_equiv

/-- info: 'Fixed.Continuation.abort_interacts_cleanly' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Continuation.abort_interacts_cleanly

/-- info: 'Fixed.Continuation.mixed_ops_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Continuation.mixed_ops_equiv

/-- info: 'Fixed.Handlers.Fits.moved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Handlers.Fits.moved

/-- info: 'Fixed.Handlers.finds_nearest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Handlers.finds_nearest

/-- info: 'Fixed.Handlers.whole_is_wrong' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Handlers.whole_is_wrong

/-- info: 'Fixed.Handlers.border_is_right' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Handlers.border_is_right

/-- info: 'Fixed.Memory.Runtime.capture_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.capture_ok

/-- info: 'Fixed.Memory.Runtime.dup_shot_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.dup_shot_ok

/-- info: 'Fixed.Memory.Runtime.resume_unique_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.resume_unique_ok

/-- info: 'Fixed.Memory.Runtime.resume_shared_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.resume_shared_ok

/-- info: 'Fixed.Memory.Runtime.drop_unresumed_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.drop_unresumed_ok

/-- info: 'Fixed.Memory.Runtime.excl_reuse_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.excl_reuse_unsound

/-- info: 'Fixed.Memory.Runtime.guarded_reuse_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.guarded_reuse_ok

/-- info: 'Fixed.Memory.Runtime.frame_across_yield_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.frame_across_yield_unsound

/-- info: 'Fixed.Memory.Runtime.local_kframe_reset_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.local_kframe_reset_ok

/-- info: 'Fixed.Memory.Runtime.kframe_heap_ref_requires_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.kframe_heap_ref_requires_heap

/-- info: 'Fixed.FirstStep.peel_equiv' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.FirstStep.peel_equiv

/-- info: 'Fixed.FirstStep.peel_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.FirstStep.peel_zero

/-- info: 'Fixed.FirstStep.mul_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.FirstStep.mul_range

/-- info: 'Fixed.FirstStep.div_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.FirstStep.div_range

/-- info: 'Fixed.FirstStep.rem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.FirstStep.rem_range

/-- info: 'Fixed.FirstStep.checksum_peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.FirstStep.checksum_peel

/-- info: 'Fixed.FirstStep.checksum_boundary' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.FirstStep.checksum_boundary

/-- info: 'Fixed.FirstStep.unproved_start_differs' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.FirstStep.unproved_start_differs

/-- info: 'Fixed.LocalClause.local_clause_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.LocalClause.local_clause_equiv

/-- info: 'Fixed.LocalClause.resumptions' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.LocalClause.resumptions

/-- info: 'Fixed.LocalClause.uninstalled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.LocalClause.uninstalled

/-- info: 'Fixed.LocalClause.uninstalled_needs_no_border' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.LocalClause.uninstalled_needs_no_border

/-- info: 'Fixed.Spines.read_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Spines.read_eval

/-- info: 'Fixed.Spines.fold_unfolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Spines.fold_unfolds

/-- info: 'Fixed.Spines.fold_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Spines.fold_correct

/-- info: 'Fixed.Spines.part_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Spines.part_refused

/-- info: 'Fixed.RecursiveInline.helper_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.helper_equiv

/-- info: 'Fixed.RecursiveInline.helper_needs_its_body' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.helper_needs_its_body

/-- info: 'Fixed.RecursiveInline.splice_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.splice_equiv

/-- info: 'Fixed.RecursiveInline.split_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.split_equiv

/-- info: 'Fixed.RecursiveInline.inline_call_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.inline_call_equiv

/-- info: 'Fixed.RecursiveInline.share_dominating_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.share_dominating_equiv

/-- info: 'Fixed.RecursiveInline.affine_add_sub_cancel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.affine_add_sub_cancel

/-- info: 'Fixed.RecursiveInline.affine_fib_overlap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.affine_fib_overlap

/-- info: 'Fixed.RecursiveInline.saturating_not_affine' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.saturating_not_affine

/-- info: 'Fixed.RecursiveInline.effectful_share_differs' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.effectful_share_differs

/-- info: 'Fixed.RecursiveInline.linear_resource_share_differs' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.linear_resource_share_differs

/-- info: 'Fixed.RecursiveInline.trap_reorder_differs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.RecursiveInline.trap_reorder_differs

/-- info: 'Fixed.BitOps.safeZeroDist_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.BitOps.safeZeroDist_lt

/-- info: 'Fixed.BitOps.safeClampDist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.safeClampDist_lt

/-- info: 'Fixed.BitOps.safeDist_trunc_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.safeDist_trunc_exact

/-- info: 'Fixed.BitOps.safeShl_eq_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.BitOps.safeShl_eq_total

/-- info: 'Fixed.BitOps.safeLShr_eq_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.BitOps.safeLShr_eq_total

/-- info: 'Fixed.BitOps.safeAShr_eq_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.safeAShr_eq_total

/-- info: 'Fixed.BitOps.and_le_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.and_le_left

/-- info: 'Fixed.BitOps.and_le_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.and_le_right

/-- info: 'Fixed.BitOps.and_255_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.and_255_bound

/-- info: 'Fixed.BitOps.totalLShr_le_self' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Fixed.BitOps.totalLShr_le_self

/-- info: 'Fixed.BitOps.totalLShr_const_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.totalLShr_const_bound

/-- info: 'Fixed.BitOps.bitIndexLowered_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.bitIndexLowered_eq_spec

/-- info: 'Fixed.BitOps.popcount_le_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.popcount_le_width

/-- info: 'Fixed.BitOps.popcount_not_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.popcount_not_add

/-- info: 'Fixed.BitOps.leadingZeros_le_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.leadingZeros_le_width

/-- info: 'Fixed.BitOps.trailingZeros_le_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.trailingZeros_le_width

/-- info: 'Fixed.BitOps.leading_add_trailing_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.leading_add_trailing_lt

/-- info: 'Fixed.BitOps.lowestBit_eq_oneHot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.lowestBit_eq_oneHot

/-- info: 'Fixed.BitOps.lowestBit_disjoint_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.lowestBit_disjoint_clear

/-- info: 'Fixed.BitOps.lowestBit_or_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.lowestBit_or_clear

/-- info: 'Fixed.BitOps.clearLowest_eq_and_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.clearLowest_eq_and_sub

/-- info: 'Fixed.BitOps.popcount_clearLowest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.popcount_clearLowest

/-- info: 'Fixed.BitOps.trailingZeros_clearLowest_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.trailingZeros_clearLowest_gt

/-- info: 'Fixed.BitOps.foldSetBitsBounded_fuel_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.foldSetBitsBounded_fuel_indep

/-- info: 'Fixed.BitOps.foldSetBits_reconstructs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.foldSetBits_reconstructs

/-- info: 'Fixed.BitOps.foldSetBits_visits_countOnes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.foldSetBits_visits_countOnes

/-- info: 'Fixed.BitOps.rotl_mod_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.rotl_mod_width

/-- info: 'Fixed.BitOps.rotr_mod_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.rotr_mod_width

/-- info: 'Fixed.BitOps.rot_trunc_mod_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.BitOps.rot_trunc_mod_exact

/-- info: 'Fixed.BitOps.rotateLeft_eq_shift_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.rotateLeft_eq_shift_or

/-- info: 'Fixed.BitOps.rotateRight_eq_shift_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.rotateRight_eq_shift_or

/-- info: 'Fixed.BitOps.rotr_rotl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.rotr_rotl

/-- info: 'Fixed.BitOps.rotl_rotr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.rotl_rotr

/-- info: 'Fixed.BitOps.popcount_rotl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.popcount_rotl

/-- info: 'Fixed.BitOps.popcount_rotr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.BitOps.popcount_rotr

/-- info: 'Fixed.Memory.Runtime.Borrow.same_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.same_end

/-- info: 'Fixed.Memory.Runtime.Borrow.same_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.same_divergence

/-- info: 'Fixed.Memory.Runtime.Borrow.lent_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.lent_live

/-- info: 'Fixed.Memory.Runtime.Borrow.lent_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.lent_safe

/-- info: 'Fixed.Memory.Runtime.Borrow.owned_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.owned_clean

/-- info: 'Fixed.Memory.Runtime.Borrow.same_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.same_heap

/-- info: 'Fixed.Memory.Runtime.Borrow.frame_deep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.frame_deep

/-- info: 'Fixed.Memory.Runtime.Borrow.heap_deep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.heap_deep

/-- info: 'Fixed.Memory.Runtime.Borrow.frame_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.frame_free

/-- info: 'Fixed.Memory.Runtime.Borrow.check_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.check_ran

/-- info: 'Fixed.Memory.Runtime.Borrow.check_borrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.check_borrows

/-- info: 'Fixed.Memory.Runtime.Borrow.builds_start' does not depend on any axioms -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.builds_start

/-- info: 'Fixed.Memory.Runtime.Borrow.builds_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.builds_ok

/-- info: 'Fixed.Memory.Runtime.Borrow.builds_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.builds_stop

/-- info: 'Fixed.Memory.Runtime.Borrow.Examples.fork_hangs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.Examples.fork_hangs

/-- info: 'Fixed.Memory.Runtime.Borrow.Examples.fork_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Borrow.Examples.fork_differs

/-- info: 'Fixed.Memory.Runtime.Framed.framed_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.framed_fixed

/-- info: 'Fixed.Memory.Runtime.Framed.framed_most' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.framed_most

/-- info: 'Fixed.Memory.Runtime.Framed.framed_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.framed_not

/-- info: 'Fixed.Memory.Runtime.Framed.step_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.step_sound

/-- info: 'Fixed.Memory.Runtime.Framed.step_rests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.step_rests

/-- info: 'Fixed.Memory.Runtime.Framed.runs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.runs_ok

/-- info: 'Fixed.Memory.Runtime.Framed.framed_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.framed_lands

/-- info: 'Fixed.Memory.Runtime.Framed.onFrames_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.onFrames_adds

/-- info: 'Fixed.Memory.Runtime.Framed.framed_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.framed_free

/-- info: 'Fixed.Memory.Runtime.Framed.lent_shared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Framed.lent_shared

/-- info: 'Fixed.Memory.Runtime.Spare.hits_need' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Spare.hits_need

/-- info: 'Fixed.Memory.Runtime.Spare.growing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Spare.growing_iff

/-- info: 'Fixed.Memory.Runtime.Spare.spare_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Spare.spare_reads

/-- info: 'Fixed.Memory.Runtime.Spare.spare_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Spare.spare_short

/-- info: 'Fixed.Memory.Runtime.Spare.zero_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Spare.zero_unused

/-- info: 'Fixed.Memory.Runtime.Spare.added_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Spare.added_right

/-- info: 'Fixed.Memory.Runtime.Results.run_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.run_fine

/-- info: 'Fixed.Memory.Runtime.Results.result_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.result_live

/-- info: 'Fixed.Memory.Runtime.Results.run_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.run_kept

/-- info: 'Fixed.Memory.Runtime.Results.take_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.take_ok

/-- info: 'Fixed.Memory.Runtime.Results.take_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.take_drop

/-- info: 'Fixed.Memory.Runtime.Results.read_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.read_same

/-- info: 'Fixed.Memory.Runtime.Results.builds_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.builds_lend

/-- info: 'Fixed.Memory.Runtime.Results.fork_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.fork_kept

/-- info: 'Fixed.Memory.Runtime.Results.lane_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.lane_same

/-- info: 'Fixed.Memory.Runtime.Results.join_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.join_take

/-- info: 'Fixed.Memory.Runtime.Results.Examples.code_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Results.Examples.code_passes

/-- info: 'Fixed.Memory.Runtime.ends_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.ends_ok

/-- info: 'Fixed.Memory.Runtime.once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.once

/-- info: 'Fixed.Memory.Runtime.Lent.step_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Lent.step_shown

/-- info: 'Fixed.Memory.Runtime.Lent.exec_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Lent.exec_real

/-- info: 'Fixed.Memory.Runtime.Lent.loan_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Lent.loan_live

/-- info: 'Fixed.Memory.Runtime.Lent.loan_live_spared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Lent.loan_live_spared

/-- info: 'Fixed.Memory.Runtime.Lent.loan_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Lent.loan_join

/-- info: 'Fixed.Memory.Runtime.Lent.lane_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fixed.Memory.Runtime.Lent.lane_refuses
