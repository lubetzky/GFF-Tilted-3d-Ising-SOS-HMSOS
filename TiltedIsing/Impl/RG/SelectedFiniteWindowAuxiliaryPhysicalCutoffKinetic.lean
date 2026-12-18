-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedForwardLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftQuadraticVariation
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftWeightedTests
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import all TiltedIsing.Impl.RG.ReferenceUVTorusInfraredVariation

/-! # The actual compensated kinetic tuples with the auxiliary limit first -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem map_weightedVariation_tendsto_of_contraction
    {f : ℕ} [Nonempty (Slots f 0)] {I : Type*} {l : Filter I}
    (U : I → VM f 0) (V : VM f 0) (s : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (h : Tendsto (fun i => ∫⁻ x, referencePlanar_steinerWeight 0 x ∂(U i - V).variation) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, referencePlanar_steinerWeight 0 x
      ∂((U i).map (fun x => s • x) - V.map (fun x => s • x)).variation) l (𝓝 0) := by
  let S (x : Pos f 0) := s • x
  have hS : Measurable S := measurable_const_smul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun i => ?_
  change (∫⁻ x, referencePlanar_steinerWeight 0 x ∂((U i).map S - V.map S).variation) ≤ _
  rw [← vmap_sub (U i) V S]
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map (referencePlanar_steinerWeight_measurable 0) hS]
  exact lintegral_mono fun x => referencePlanar_p115_steinerWeight_smul_le s 0 hs hs₁ le_rfl x

/-- On the selected physical windows each compensated tuple admits the
auxiliary period limit followed by removal of the physical UV cutoff.
Both the signed bare words and the kinetic subtraction use the same ratio. -/
theorem selectedAuxiliaryCompensatedWindow_periodFirst_cutoff_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (hSize : 1 ≤ (c/2)*L)
      (g : ℝ) (z : ℂ) (hz : ‖z‖ < 1/4),
      let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
      let Z (N : ℕ) := zAt (w N) g 0
      Tendsto Z atTop (𝓝 z) →
      ∀ (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord),
      let BSide := {B : ℝ // 0 < B}
      let m : Filter BSide := comap Subtype.val atTop
      let β k := auxiliaryCompensatedColors (p k)
      let F (N : ℕ) (B : BSide) := selectedAuxiliaryBareWordKineticRead D B (Z N) β
        (fun k => auxiliaryCompensatedMeasure (w N) g (c/2*B.val) (Z N) (p k))
      ∃ A : ℕ → ℂ, ∃ v : ℂ, (∀ᶠ N in atTop, Tendsto (F N) m (𝓝 (A N))) ∧
        Tendsto A atTop (𝓝 v) := by
  classical
  intro D c
  filter_upwards [finiteWindow_ordinaryLift_cutoff_quadraticVariation_tail D] with L hCut
  intro hL hSize g z hz w Z hZ r p BSide m β F
  let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
  let μ (N k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (lift (w N) (n+1) Fin.elim0 α (o k)).plane
  choose ν hν hLim using fun (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) =>
    hCut hL hSize (n+1) (2*(k+1)) (Nat.succ_pos _) (by omega) (even_two_mul _) α (o k)
  let U (N k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (μ N k n α).map (fun x => (c/2) • x)
  let V (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (ν k n α).map (fun x => (c/2) • x)
  have hs := packet7InitialRadius_half_pos D
  have hs₁ : c/2 ≤ 1 := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
  have hU : ∀ N k n α κ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(U N k n α).variation) < ⊤ := by
    intro N k n α κ
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) (measurable_const_smul _)]
    exact finiteWindowLift_planarSteinerMass_lt_top (w N) (n+1) hL (even_two_mul _)
      κ (c/2) Fin.elim0 α (o k)
  have hV : ∀ k n α κ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V k n α).variation) < ⊤ := by
    intro k n α κ
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) (measurable_const_smul _)]
    exact hν k n α κ (c/2)
  have hWeight (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :
      Tendsto (fun N => ∫⁻ x, referencePlanar_steinerWeight 0 x
        ∂(U N k n α - V k n α).variation) atTop (𝓝 0) := by
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    exact map_weightedVariation_tendsto_of_contraction (fun N => μ N k n α)
      (ν k n α) (c/2) hs.le hs₁ (hLim k n α)
  obtain ⟨A,v,hAux,_,hA⟩ := selectedAuxiliaryCompensatedTuple_periodFirst_tendsto P i g atTop
    Z z hz hZ U V (Eventually.of_forall hU) (fun k n α => hV k n α 0) hWeight r p
  refine ⟨A,v, hAux.mono fun N hN => hN.congr fun B => ?_, hA⟩
  congr 1

/-- The signed auxiliary limits converge along cutoff-first physical
exhaustion, with the limiting incoming ratio supplied on that filter. -/
theorem selectedAuxiliaryCompensatedWindow_periodFirst_physical_tendsto_of_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
    (z : ℂ) (hz : ‖z‖ < 1/4) (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let S := {L : ℝ // max 1 (c/2)⁻¹ ≤ L}
    let l := (atTop : Filter S).curry (atTop : Filter ℕ)
    let w (a : S × ℕ) : Window :=
      ⟨D,a.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans a.1.property),a.2⟩
    let Z (a : S × ℕ) := zAt (w a) g 0
    Tendsto Z l (𝓝 z) →
    let BSide := {B : ℝ // 0 < B}
    let m : Filter BSide := comap Subtype.val atTop
    let F (a : S × ℕ) (B : BSide) := selectedAuxiliaryBareWordKineticRead D B (Z a)
      (fun k => auxiliaryCompensatedColors (p k))
      (fun k => auxiliaryCompensatedMeasure (w a) g (c/2*B.val) (Z a) (p k))
    ∃ A : S × ℕ → ℂ, ∃ v : ℂ, (∀ᶠ a in l, Tendsto (F a) m (𝓝 (A a))) ∧
      Tendsto A l (𝓝 v) := by
  classical
  intro D c S l w Z hZ BSide m F
  let : Nonempty S := ⟨⟨_,le_rfl⟩⟩
  have : IsDirectedOrder S := ⟨fun a b =>
    ⟨⟨max a.val b.val,a.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
  let : l.NeBot := by
    apply Filter.neBot_iff.2
    intro h
    have hh : ∀ᶠ _ : S × ℕ in l, False := by rw [h]; simp
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
  let μ (a : S × ℕ) (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (lift (w a) (n+1) Fin.elim0 α (o k)).plane
  choose ν hFin hLim using fun (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) =>
    finiteWindow_ordinaryLift_quadraticVariation_tendsto D (n+1) (2*(k+1))
      (Nat.succ_pos _) (by omega) (even_two_mul _) α
  let Q (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (((2*(k+1) : ℕ) : ℂ)⁻¹ • ∑ t, (ν k n α t).map (referenceUV_reanchor (o k)))
  let U (a : S × ℕ) (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (μ a k n α).map (fun x => (c/2) • x)
  let V (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (Q k n α).map (fun x => (c/2) • x)
  have hs := packet7InitialRadius_half_pos D
  have hs₁ : c/2 ≤ 1 := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
  have hU : ∀ a k n α κ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(U a k n α).variation) < ⊤ := by
    intro a k n α κ
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) (measurable_const_smul _)]
    exact finiteWindowLift_planarSteinerMass_lt_top (w a) (n+1)
      ((le_max_left _ _).trans a.1.property) (even_two_mul _) κ (c/2) Fin.elim0 α (o k)
  have hV : ∀ k n α, (∫⁻ x, referencePlanar_steinerWeight 0 x ∂(V k n α).variation) < ⊤ := by
    intro k n α
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable 0) (measurable_const_smul _)]
    exact (lintegral_mono fun x => referencePlanar_p115_steinerWeight_smul_le _ 0 hs.le hs₁ le_rfl x).trans_lt
      (hLim k n α (o k)).1
  have hWeight (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :
      Tendsto (fun a => ∫⁻ x, referencePlanar_steinerWeight 0 x
        ∂(U a k n α - V k n α).variation) l (𝓝 0) := by
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    exact map_weightedVariation_tendsto_of_contraction (fun a => μ a k n α) (Q k n α)
      (c/2) hs.le hs₁ (hLim k n α (o k)).2
  obtain ⟨A,v,hAux,_,hA⟩ := selectedAuxiliaryCompensatedTuple_periodFirst_tendsto P i g l
    Z z hz hZ U V (Eventually.of_forall hU) hV hWeight r p
  refine ⟨A,v,hAux.mono fun a ha => ha.congr fun B => ?_,hA⟩
  congr 1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
