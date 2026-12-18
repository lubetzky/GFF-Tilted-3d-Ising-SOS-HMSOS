-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairSmearing

/-! # Joint smearing through the ordered pair field roots -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Absolute mass over the second relative anchor, field coordinates and roots
allows both labelled profiles to be summed through the signed ordered field.
The first profile pays the common translation. -/
theorem packet8RouteB_orderedPair_smear_roots_of_relativeRootMass {p : Fin 2 → ℝ × ℝ}
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (g : JetKernelOneStepPairingData p) (A B : Pt → ℂ)
    (hA : Summable fun u => ‖A u‖) (hB : Summable fun v => ‖B v‖)
    (c : Fin 2 → Fin 3) {n : ℕ} (a : Fin n → JetLeg)
    (hOrigin : Summable fun q : Pt × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖orderedFieldRoot g U [(0,c 0),(q.1,c 1)] q.2.1 n a q.2.2‖) :
    let W (q : Pt × Pt) : SourceWord := [(q.1,c 0),(q.2,c 1)]
    Summable (fun y : (Pt × Pt) × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖(A y.1.1 * B y.1.2) * orderedFieldRoot g U (W y.1) y.2.1 n a y.2.2‖) ∧
    ∀ x : Fin n → Pt,
      routeBSmear₂ A B c (orderedField g U) n a x =
        ∑' i, ∑' q : Pt × Pt, (A q.1 * B q.2) * orderedFieldRoot g U (W q) i n a x := by
  intro W
  let X := OrderedFieldRoot × (Fin n → Pt)
  let M : ℝ := ∑' v, ‖B v‖
  let f (q : Pt × X) := ‖orderedFieldRoot g U [(0,c 0),(q.1,c 1)] q.2.1 n a q.2.2‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hMbound (v : Pt) : ‖B v‖ ≤ M := hB.le_tsum v fun _ _ => norm_nonneg _
  let E : (Pt × Pt) × X ≃ Pt × (Pt × X) :=
    { toFun := fun y => (y.1.1, y.1.2 - y.1.1, y.2.1, fun j => y.2.2 j - selectedPatchFourierCoord y.1.1)
      invFun := fun y => ((y.1, y.2.1 + y.1), y.2.2.1, fun j => y.2.2.2 j + selectedPatchFourierCoord y.1)
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  have hTranslate (q : Pt × Pt) (i : OrderedFieldRoot) (x : Fin n → Pt) :
      ‖orderedFieldRoot g U (W q) i n a x‖ =
        f (q.2 - q.1, i, fun j => x j - selectedPatchFourierCoord q.1) := by
    let t := selectedPatchFourierCoord q.1
    have ht : selectedPatchFourierCoord t = q.1 := by
      ext <;> simp [t, selectedPatchFourierCoord]
    have h := hU.orderedFieldRoot g [(0,c 0),(q.2 - q.1,c 1)] t i n a (fun j => x j - t)
    simp only [List.map_cons, List.map_nil, physicalT2ShiftEdge, ht, zero_add, sub_add_cancel] at h
    simp only [W, f, h, norm_mul, renormalizedLatticeCharacter_norm, mul_one, t]
  have hMajor : Summable (fun y : Pt × (Pt × X) => ‖A y.1‖ * M * f y.2) := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (mul_nonneg (norm_nonneg _) hM)
      (norm_nonneg _))).2
    refine ⟨fun u => hOrigin.mul_left (‖A u‖ * M), ?_⟩
    simpa only [tsum_mul_left, mul_assoc] using hA.mul_right (M * ∑' q, f q)
  have hJoint : Summable (fun y : (Pt × Pt) × X =>
      ‖(A y.1.1 * B y.1.2) * orderedFieldRoot g U (W y.1) y.2.1 n a y.2.2‖) := by
    refine (hMajor.comp_injective E.injective).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro y
    simp only [Function.comp_apply, E, Equiv.coe_fn_mk, norm_mul, hTranslate]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hMbound y.1.2) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨hJoint, fun x => ?_⟩
  let F (y : (Pt × Pt) × OrderedFieldRoot) :=
    (A y.1.1 * B y.1.2) * orderedFieldRoot g U (W y.1) y.2 n a x
  let pack (y : (Pt × Pt) × OrderedFieldRoot) : (Pt × Pt) × X := (y.1, y.2, x)
  have hPack : Function.Injective pack := by
    intro y z e
    have hAnchors := congrArg (fun w : (Pt × Pt) × X => w.1) e
    have hRoot := congrArg (fun w : (Pt × Pt) × X => w.2.1) e
    exact Prod.ext hAnchors hRoot
  have hF : Summable F := (hJoint.comp_injective hPack).of_norm
  have hRoot (q : Pt × Pt) :
      Summable (fun i => ‖orderedFieldRoot g U (W q) i n a x‖) := by
    let embed (i : OrderedFieldRoot) : Pt × X := (q.2 - q.1, i, fun j => x j - selectedPatchFourierCoord q.1)
    have hInjective : Function.Injective embed := fun _ _ e => congrArg (fun v => v.2.1) e
    exact (hOrigin.comp_injective hInjective).congr (fun i => (hTranslate q i x).symm)
  calc
    _ = ∑' q, ∑' i, F (q, i) := by
      apply tsum_congr
      intro q
      change (A q.1 * B q.2) * orderedField g U (W q) n a x = _
      rw [orderedField_eq_tsum_roots_of_summable _ _ _ _ _ _ (hRoot q)]
      exact tsum_mul_left.symm
    _ = ∑' y, F y := hF.tsum_prod.symm
    _ = ∑' i, ∑' q, F (q, i) := by
      rw [← (Equiv.prodComm OrderedFieldRoot (Pt × Pt)).tsum_eq F]
      exact hF.prod_symm.tsum_prod

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
