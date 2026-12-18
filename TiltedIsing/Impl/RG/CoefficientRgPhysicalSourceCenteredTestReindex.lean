-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorPairing
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJointPairing

/-! # Centering the full marked contraction against retained tests -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The two marked positions can be centered inside any test of the
complete assignment, including tests at a shifted retained position.
The kernel is supported at the source after localization (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). Absolute convergence of the uncentered test and the slice with both
marked sites at the source justifies grouping by complementary positions. -/
theorem sourceRGMarkedBilinear_test_reindex_of_pinned
    {m : ℕ} {i l : Fin m} (hil : i ≠ l) (α : Fin m → JetLeg)
    {K : (Fin 2 → ℤ × ℤ) → ℂ} (hK : Summable K)
    (F : (Fin m → JetLeg × (ℤ × ℤ)) → ℂ) :
    let X := Fin m → ℤ × ℤ
    let z (x : X) := fun j => (α j, x j)
    let w (x : X) := sourceRGMarkedOccurrenceAssignment (z x) i l 0
    let P (x : X) : Fin 2 → ℤ × ℤ := ![x i, x l]
    let left (x : X) := (K (P x) - sourceBilinearLocal K (P x)) * F (z x)
    let right (x : X) := K (P x) * (F (z x) - F (w x))
    Summable (fun x => ‖K (P x) * F (z x)‖) →
    Summable (fun x : {x : X // P x = 0} => ‖F (z x.val)‖) →
    Summable left ∧ Summable right ∧ (∑' x, left x) = ∑' x, right x := by
  intro X z w P left right hF hpin
  let Y := {j : Fin m // j ≠ i ∧ j ≠ l} → ℤ × ℤ
  let e : (Y × (Fin 2 → ℤ × ℤ)) ≃ X := sourceRGMarkedPositionEquiv i l hil
  have hP (y : Y) (x : Fin 2 → ℤ × ℤ) : P (e (y, x)) = x :=
    congrArg Prod.snd (e.symm_apply_apply (y, x))
  have hw (y : Y) (x : Fin 2 → ℤ × ℤ) :
      z (e (y, x)) = sourceRGMarkedOccurrenceAssignment (z (e (y, 0))) i l x :=
    sourceRGMarkedPositionEquiv_eq_assignment i l hil α (y, x)
  have hc (y : Y) (x : Fin 2 → ℤ × ℤ) : w (e (y, x)) = z (e (y, 0)) :=
    (congrArg (fun v => sourceRGMarkedOccurrenceAssignment v i l 0) (hw y x)).trans
      ((sourceRGMarkedOccurrenceAssignment_overwrite _ i l x 0).trans (hw y 0).symm)
  let f (y : Y) (x : Fin 2 → ℤ × ℤ) := F (z (e (y, x)))
  have hu : Summable (fun u : Y × (Fin 2 → ℤ × ℤ) => ‖K u.2 * f u.1 u.2‖) := by
    refine (e.summable_iff.mpr hF).congr ?_
    rintro ⟨y, x⟩
    change ‖K (P (e (y, x))) * f y x‖ = _
    rw [hP y x]
  let pin (y : Y) : {x : X // P x = 0} := ⟨e (y, 0), hP y 0⟩
  have hpinj : Function.Injective pin := by
    intro y y' he
    have he' : e (y, 0) = e (y', 0) := congrArg Subtype.val he
    exact congrArg Prod.fst (e.injective he')
  have hf : Summable (fun y : Y => ‖f y 0‖) := by
    refine (hpin.comp_injective hpinj).congr ?_
    intro y
    change ‖F (z (e (y, 0)))‖ = ‖f y 0‖
    rfl
  let L (u : Y × (Fin 2 → ℤ × ℤ)) := (K u.2 - sourceBilinearLocal K u.2) * f u.1 u.2
  let R (u : Y × (Fin 2 → ℤ × ℤ)) := K u.2 * (f u.1 u.2 - f u.1 0)
  have hs : (Summable (fun u => ‖L u‖)) ∧ (Summable (fun u => ‖R u‖)) ∧
      (∑' u, L u) = ∑' u, R u :=
    sourceBilinearRemainder_jointPairing_eq_of_summable hK f hu hf
  have hL (u : Y × (Fin 2 → ℤ × ℤ)) : L u = left (e u) := by
    rcases u with ⟨y, x⟩
    change _ = (K (P (e (y, x))) - sourceBilinearLocal K (P (e (y, x)))) * f y x
    rw [hP y x]
  have hR (u : Y × (Fin 2 → ℤ × ℤ)) : R u = right (e u) := by
    rcases u with ⟨y, x⟩
    change _ = K (P (e (y, x))) * (f y x - F (w (e (y, x))))
    rw [hP y x, hc y x]
  have hleft : Summable (left ∘ e) := hs.1.of_norm.congr hL
  have hright : Summable (right ∘ e) := hs.2.1.of_norm.congr hR
  refine ⟨e.summable_iff.mp hleft, e.summable_iff.mp hright, ?_⟩
  rw [← e.tsum_eq left, ← e.tsum_eq right]
  exact (tsum_congr hL).symm.trans (hs.2.2.trans (tsum_congr hR))

end TiltedIsing.Impl.RG
