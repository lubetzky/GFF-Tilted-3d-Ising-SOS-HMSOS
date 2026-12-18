-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePacketSum
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePairSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreNormalization
import Mathlib.Tactic

/-! # The signed top plaquette sum with the physical leg labels -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem barePlaquette_value_zero_of_jet (a : ℝ)
    (l : Fin 4 → JetLeg) (x : Fin 4 → Position)
    (h : ¬ ∀ i, (l i).2 = JetMultiIndex.zero) :
    (printedPreparedBareTerm a .plaquette).value 4 l x = 0 := by
  change (if printedBareAddress (fun i => chartCellSite (l i).1 (x i)) = .plaquette then
    (chartCellBare a).value 4 l x else 0) = 0
  simp [chartCellBare, h]

private theorem preparedPlaquette_packet_jet
    (D : InfraredShellData) {j : ℕ} (q : Probe j 2)
    (i : Fin 2) (α : Fin 4) (x : Position) :
    (preparedParentCellProbe D q).jetValue i (α, JetMultiIndex.zero) x =
      if q.color i = α then
        (preparedParentCellPacket D (q.packet i) (q.color i)).value (jetShellSite x)
      else 0 := by
  change (((preparedParentCellPacket D
    (if q.color i = α then q.packet i else _) α).jet JetMultiIndex.zero).value
      (jetShellSite x)) = _
  by_cases h : q.color i = α
  · cases h
    rw [ite_eq_left rfl, ite_eq_left rfl, JetLowFunction.jet_zero]
  · rw [ite_eq_right h, ite_eq_right h]
    exact freshPacket_zero_value D j _ _ _

/-- In a summable ordered row of the bare plaquette, the retained
charges are fixed by the two packet labels and all jet orders are zero. -/
theorem printedPreparedBare_onePair_fastLabels_of_summable
    (D : InfraredShellData) {j : ℕ} (a : ℝ) (q : Probe j 2)
    (g : (JetLeg × Position) → (JetLeg × Position) → ℂ)
    (hzero : ∀ (p r : Fin 4) (x y : Position), ¬(p.val % 2 = 0 ∧ r.val % 2 ≠ 0) →
      g (chartZeroJetSite p x) (chartZeroJetSite r y) = 0) :
    let B := printedPreparedBareTerm a .plaquette
    let φ := preparedParentCellProbe D q
    let V (i : Fin 2) (x : Position) :=
      (preparedParentCellPacket D (q.packet i) (q.color i)).value (jetShellSite x)
    let f (v : Fin 4 → JetLeg × Position) :=
      if (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0 then
        B.value 4 (fun i => (v i).1) (fun i => (v i).2) * g (v 0) (v 1) *
          (φ.jetValue 0 (v 2).1 (v 2).2 * φ.jetValue 1 (v 3).1 (v 3).2)
      else 0
    Summable f →
      (∑' v, f v) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑' x : Fin 4 → Position,
          B.value 4 (fun i => ((![α, β, q.color 0, q.color 1] : Fin 4 → Fin 4) i,
            JetMultiIndex.zero)) x *
          (g (chartZeroJetSite α (x 0)) (chartZeroJetSite β (x 1)) * (V 0 (x 2) * V 1 (x 3))) := by
  intro B φ V f hf
  let e : ((Fin 4 → JetLeg) × (Fin 4 → Position)) ≃ (Fin 4 → JetLeg × Position) :=
    ⟨fun p i => (p.1 i, p.2 i), fun p => (fun i => (p i).1, fun i => (p i).2),
      fun _ => rfl, fun _ => rfl⟩
  have hF : Summable (f ∘ e) := hf.comp_injective e.injective
  rw [← e.tsum_eq f]
  change (∑' p, (f ∘ e) p) = _
  rw [hF.tsum_prod', tsum_fintype]
  swap
  · intro l
    exact hF.prod_factor l
  let L (p : Fin 4 × Fin 4) (i : Fin 4) : JetLeg :=
    ((![p.1, p.2, q.color 0, q.color 1] : Fin 4 → Fin 4) i, JetMultiIndex.zero)
  have hL : Function.Injective L := by
    intro p p' hp
    have h₀ : p.1 = p'.1 := congrArg (fun a : JetLeg => a.1) (congrFun hp 0)
    have h₁ : p.2 = p'.2 := congrArg (fun a : JetLeg => a.1) (congrFun hp 1)
    exact Prod.ext h₀ h₁
  have hfactor (l : Fin 4 → JetLeg) (hl : l ∉ Set.range L) (x : Fin 4 → Position) :
      f (e (l, x)) = 0 := by
    by_cases hz : ∀ i, (l i).2 = JetMultiIndex.zero
    · have hn : q.color 0 ≠ (l 2).1 ∨ q.color 1 ≠ (l 3).1 := by
        by_contra! hn
        apply hl
        refine ⟨((l 0).1, (l 1).1), funext fun i => ?_⟩
        fin_cases i
        · exact Prod.ext rfl (hz 0).symm
        · exact Prod.ext rfl (hz 1).symm
        · exact Prod.ext hn.1 (hz 2).symm
        · exact Prod.ext hn.2 (hz 3).symm
      rcases hn with hn | hn
      · have he := preparedPlaquette_packet_jet D q 0 (l 2).1 (x 2)
        have hjet : φ.jetValue 0 (l 2) (x 2) = 0 := by
          rw [show l 2 = ((l 2).1, JetMultiIndex.zero) from Prod.ext rfl (hz 2)]
          exact he.trans (ite_eq_right hn)
        simp [f, e, hjet]
      · have he := preparedPlaquette_packet_jet D q 1 (l 3).1 (x 3)
        have hjet : φ.jetValue 1 (l 3) (x 3) = 0 := by
          rw [show l 3 = ((l 3).1, JetMultiIndex.zero) from Prod.ext rfl (hz 3)]
          exact he.trans (ite_eq_right hn)
        simp [f, e, hjet]
    · have hB : B.value 4 l x = 0 := barePlaquette_value_zero_of_jet a l x hz
      simp [f, e, hB]
  let A (l : Fin 4 → JetLeg) := ∑' x : Fin 4 → Position, (f ∘ e) (l, x)
  change (∑ l, A l) = _
  have hsupport : Function.support A ⊆ Set.range L := by
    intro l hl
    by_contra h
    exact hl (by simp [A, hfactor l h])
  have hsum : (∑ l, A l) = ∑ p : Fin 4 × Fin 4, A (L p) := by
    calc
      _ = ∑ l ∈ Finset.univ.image L, A l := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => ?_)
        by_contra hne
        obtain ⟨p, rfl⟩ := hsupport hne
        exact hl (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
      _ = _ := Finset.sum_image fun _ _ _ _ h => hL h
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => tsum_congr fun x => ?_
  have hp₀ := preparedPlaquette_packet_jet D q 0 (q.color 0) (x 2)
  have hp₁ := preparedPlaquette_packet_jet D q 1 (q.color 1) (x 3)
  simp only [ite_true] at hp₀ hp₁
  change (if α.val % 2 = 0 ∧ β.val % 2 ≠ 0 then
    B.value 4 (L (α, β)) x * g (chartZeroJetSite α (x 0)) (chartZeroJetSite β (x 1)) *
      (φ.jetValue 0 (q.color 0, JetMultiIndex.zero) (x 2) *
       φ.jetValue 1 (q.color 1, JetMultiIndex.zero) (x 3)) else 0) = _
  rw [hp₀, hp₁]
  split_ifs with hb
  · exact mul_assoc _ _ _
  · simp [hzero _ _ _ _ hb]

/-- At the actual physical packet the normalized one-pair sum has only
the two fast charge labels left to sum. Derivative labels and the other
external colours vanish inside the original coefficient. -/
theorem printedPreparedPlaquette_sum_onePair_fastLabels
    (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j) (a z : ℝ) (q : Probe j 2) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let B := printedPreparedBareTerm a .plaquette
    let φ := preparedParentCellProbe D q
    let V (i : Fin 2) (x : Position) :=
      (preparedParentCellPacket D (q.packet i) (q.color i)).value (jetShellSite x)
    (∑ i : PrintedPreparedPlaquetteOnePair,
      (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
        (1 + (z : ℂ))).lowForm 0 φ) =
      ((1 + (z : ℂ))⁻¹ / 2) * ∑ α : Fin 4, ∑ β : Fin 4, ∑' x : Fin 4 → Position,
        B.value 4 (fun i => ((![α, β, q.color 0, q.color 1] : Fin 4 → Fin 4) i, JetMultiIndex.zero)) x *
          (g (chartZeroJetSite α (x 0)) (chartZeroJetSite β (x 1)) * (V 0 (x 2) * V 1 (x 3))) := by
  intro g B φ V
  have hφ := preparedParentCellProbe_summableFirst D hj q
  let f (v : Fin 4 → JetLeg × Position) :=
    if (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0 then
      B.value 4 (fun i => (v i).1) (fun i => (v i).2) * g (v 0) (v 1) *
        (φ.jetValue 0 (v 2).1 (v 2).2 * φ.jetValue 1 (v 3).1 (v 3).2)
    else 0
  have hf : Summable f := printedPreparedPlaquette_orderedPair_summable D a φ hφ 1
  have h := printedPreparedPlaquette_sum_onePair_orderedPacket D a z φ hφ
  change _ = ((1 + (z : ℂ))⁻¹ / 2) * ∑' v, f v at h
  rw [h]
  refine congrArg (((1 + (z : ℂ))⁻¹ / 2) * ·)
    (printedPreparedBare_onePair_fastLabels_of_summable D a q g ?_ hf)
  intro p r x y h
  have h' : ¬(p.val % 2 = 0 ∧ r.val % 2 = 1 ∧ infraredLabelFlavor p = infraredLabelFlavor r) :=
    fun he => h ⟨he.1, by omega⟩
  change jetKernelOneStepShellPairing _ (chartZeroJetSite p x) (chartZeroJetSite r y) = 0
  exact ite_eq_right h'

end TiltedIsing.Impl.Reference.GMT17Printed
