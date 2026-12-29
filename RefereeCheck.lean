import MultiquadraticTower.TowerObstruction

/-!
  RefereeCheck.lean — Standalone zero-custom-tool verification for independent reviewers.
  Uses ONLY stock Lean 4 (`#check` and `#print axioms`) — no `#eval`, no Python, no scripts.
  Run: `lake env lean RefereeCheck.lean`
  Expected: every theorem below reports "does not depend on any axioms".
-/

#check @MultiquadraticTower.QExt
#print axioms MultiquadraticTower.QExt

#check @MultiquadraticTower.noFieldSqrt_lift
#print axioms MultiquadraticTower.noFieldSqrt_lift

#check @MultiquadraticTower.MultiQuad
#print axioms MultiquadraticTower.MultiQuad

#check @MultiquadraticTower.noFieldSqrt_multiQuad
#print axioms MultiquadraticTower.noFieldSqrt_multiQuad

#check @MultiquadraticTower.noFieldSqrt_removeIdx
#print axioms MultiquadraticTower.noFieldSqrt_removeIdx

#check @MultiquadraticTower.enumMasks_length
#print axioms MultiquadraticTower.enumMasks_length

#check @MultiquadraticTower.galoisAuto_comp
#print axioms MultiquadraticTower.galoisAuto_comp

#check @MultiquadraticTower.galoisAuto_involutive
#print axioms MultiquadraticTower.galoisAuto_involutive

#check @MultiquadraticTower.galoisAuto_comm
#print axioms MultiquadraticTower.galoisAuto_comm

#check @MultiquadraticTower.galoisAuto_injective
#print axioms MultiquadraticTower.galoisAuto_injective

#check @MultiquadraticTower.phantomMiddle_flips_gen
#print axioms MultiquadraticTower.phantomMiddle_flips_gen

#check @MultiquadraticTower.phantomMiddle_fixes_pair_prod
#print axioms MultiquadraticTower.phantomMiddle_fixes_pair_prod

#check @MultiquadraticTower.qext_no_order_retraction
#print axioms MultiquadraticTower.qext_no_order_retraction

#check @MultiquadraticTower.no_qrat_anchored_monotone_of_missing_sqrt
#print axioms MultiquadraticTower.no_qrat_anchored_monotone_of_missing_sqrt

#check @MultiquadraticTower.multiQuad_no_order_retraction_step
#print axioms MultiquadraticTower.multiQuad_no_order_retraction_step

#check @MultiquadraticTower.multiQuad_no_qrat_anchored_collapse_dropAny
#print axioms MultiquadraticTower.multiQuad_no_qrat_anchored_collapse_dropAny

#check @MultiquadraticTower.multiQuad_no_order_retraction_to_QRat
#print axioms MultiquadraticTower.multiQuad_no_order_retraction_to_QRat

#check @MultiquadraticTower.multiQuad_no_cross_monotone
#print axioms MultiquadraticTower.multiQuad_no_cross_monotone

#check @MultiquadraticTower.multiQuad_countable_injection_into_QRat
#print axioms MultiquadraticTower.multiQuad_countable_injection_into_QRat

#check @MultiquadraticTower.no_cross_Q30_to_Q33
#print axioms MultiquadraticTower.no_cross_Q30_to_Q33

#check @MultiquadraticTower.no_cross_Q33_to_Q30
#print axioms MultiquadraticTower.no_cross_Q33_to_Q30

#check @MultiquadraticTower.no_collapse_8D_to_4D_drop2
#print axioms MultiquadraticTower.no_collapse_8D_to_4D_drop2

#check @MultiquadraticTower.no_collapse_8D_to_4D_drop3
#print axioms MultiquadraticTower.no_collapse_8D_to_4D_drop3

#check @MultiquadraticTower.no_collapse_8D_to_4D_drop5
#print axioms MultiquadraticTower.no_collapse_8D_to_4D_drop5

#check @MultiquadraticTower.no_collapse_8D_to_1D
#print axioms MultiquadraticTower.no_collapse_8D_to_1D

#check @MultiquadraticTower.galois_2_3_5_card
#print axioms MultiquadraticTower.galois_2_3_5_card

#check @MultiquadraticTower.density_needed
#print axioms MultiquadraticTower.density_needed

#check @MultiquadraticTower.ext_retract_needed
#print axioms MultiquadraticTower.ext_retract_needed

#check @MultiquadraticTower.ext_mono_needed
#print axioms MultiquadraticTower.ext_mono_needed
