-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceInitialEndpointMass
public import TiltedIsing.Impl.RG.RouteBReferenceSampledSourcePin

/-! # Ordered source-sector sums at the Item 5 input prices -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private def routeB_pinnedEdgeEquiv (m : ℕ) (u : Pt) :
    {e : Fin (m+1) → CoefficientRgEdge // anchor (e 0) = u} ≃
      ((Fin (m+1) → Fin 3) × {z : Fin (m+1) → Pt // z 0 = u}) where
  toFun e := (fun i => (e.val i).2, ⟨anchor ∘ e.val, e.property⟩)
  invFun p := ⟨fun i => ((p.2.val i |>.1, -(p.2.val i).2), p.1 i), by
    simpa [anchor, firstTreePlanarOccurrence, Lozenge.blackVertex, selectedPatchFourierCoord]
      using p.2.property⟩
  left_inv e := by
    apply Subtype.ext
    funext i
    simp [anchor, firstTreePlanarOccurrence, Lozenge.blackVertex, selectedPatchFourierCoord]
  right_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i
    simp [anchor, firstTreePlanarOccurrence, Lozenge.blackVertex, selectedPatchFourierCoord]

private noncomputable def routeB_zeroJetLabels (G : AdaptedInfraredCutoffData) (f : ℕ) :
    {a : Fin f → JetLeg // ∀ i, (a i).2 = JetMultiIndex.zero} ≃ (Fin f → Bool × Bool) := by
  let E : {a : Fin f → JetLeg // ∀ i, (a i).2 = JetMultiIndex.zero} ≃ (Fin f → Fin 4) :=
    { toFun := fun a i => (a.val i).1
      invFun := fun l => ⟨fun i => (l i, JetMultiIndex.zero), fun _ => rfl⟩
      left_inv := fun a => Subtype.ext (funext fun i => Prod.ext rfl (a.property i).symm)
      right_inv := fun _ => rfl }
  exact (E.trans (Equiv.piCongrRight fun _ => referenceTorus_labelEquiv.symm)).trans
    (packet7C3SeedLabelEquiv G f)

private theorem routeB_orderedSectorSum_sampled (G : AdaptedInfraredCutoffData)
    (b τ : ℝ) (f m : ℕ) (hf : 2 ≤ f)
    (W : (Fin (m+1) → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin (m+1)) → ℝ × ℝ) ℂ) (u : Pt) :
    (∑' e : {e : Fin (m+1) → CoefficientRgEdge // anchor (e 0) = u},
      ∑' a : {a : Fin f → JetLeg // ∀ i, (a i).2 = JetMultiIndex.zero},
        ∑' x : Fin f → Pt,
          let y i := Sum.elim x (anchor ∘ e.val) (nativeUVC3LatticeSlots f (m+1) hf i) -
            x ⟨0, by omega⟩
          referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y i)) *
            ∑ χ, ‖routeBReferenceMixedSample G f (m+1) hf b
              (W χ (routeB_zeroJetLabels G f a)) y‖ₑ) =
      (3 : ℝ≥0∞)^(m+1) * routeBReferenceSampledSourceRows G b τ (m+1) f hf W := by
  classical
  rw [← (routeB_pinnedEdgeEquiv m u).symm.tsum_eq, ENNReal.tsum_prod']
  have hA (p : (Fin (m+1) → Fin 3) × {z : Fin (m+1) → Pt // z 0 = u}) :
      anchor ∘ ((routeB_pinnedEdgeEquiv m u).symm p).val = p.2.val := by
    exact congrArg (fun pair => pair.2.val) ((routeB_pinnedEdgeEquiv m u).apply_symm_apply p)
  simp only [hA]
  simp only [← (routeB_zeroJetLabels G f).symm.tsum_eq, Equiv.apply_symm_apply]
  let row (χ : Fin (m+1) → Bool) (α : Fin f → Bool × Bool)
      (z : {z : Fin (m+1) → Pt // z 0 = u}) (x : Fin f → Pt) :=
    let y i := Sum.elim x z.val (nativeUVC3LatticeSlots f (m+1) hf i) - x ⟨0, by omega⟩
    referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y i)) *
      ‖routeBReferenceMixedSample G f (m+1) hf b (W χ α) y‖ₑ
  simp only [Finset.mul_sum]
  change (∑' l : Fin (m+1) → Fin 3, ∑' z, ∑' α, ∑' x, ∑ χ, row χ α z x) = _
  have hRow (χ : Fin (m+1) → Bool) (α : Fin f → Bool × Bool) :
      (∑' z, ∑' x, row χ α z x) =
        ∑' y : RGAnchoredPositionTuple (f+(m+1)-1),
          referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y.val i)) *
            ‖routeBReferenceMixedSample G f (m+1) hf b (W χ α) y.val‖ₑ := by
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_prod]
    exact routeB_sourcePinnedMixedSample_tsum_eq G f m hf b (W χ α) τ u
  simp only [← tsum_fintype (L := SummationFilter.unconditional _)]
  have hSwap : (∑' z, ∑' α, ∑' x, ∑' χ, row χ α z x) =
      ∑' χ, ∑' α, ∑' z, ∑' x, row χ α z x := by
    calc
      _ = ∑' z, ∑' α, ∑' χ, ∑' x, row χ α z x := by
        congr 1
        funext z
        congr 1
        funext α
        exact ENNReal.tsum_comm
      _ = ∑' z, ∑' χ, ∑' α, ∑' x, row χ α z x := by
        congr 1
        funext z
        exact ENNReal.tsum_comm
      _ = ∑' χ, ∑' z, ∑' α, ∑' x, row χ α z x := ENNReal.tsum_comm
      _ = _ := by
        congr 1
        funext χ
        exact ENNReal.tsum_comm
  have hSample : (∑' z, ∑' α, ∑' x, ∑' χ, row χ α z x) =
      routeBReferenceSampledSourceRows G b τ (m+1) f hf W := by
    rw [hSwap]
    simp only [hRow, tsum_fintype, routeBReferenceSampledSourceRows]
  have hSample' := hSample
  simp only [tsum_fintype] at hSample'
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hSample']

/-- The ordered endpoint sector has one finite edge-colour factor per
source and uses the same sampled degree and displacement price. -/
theorem routeBReferencePhaseZeroOrderedSource_jointSectorMass_le
    (G : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (f m : ℕ) (C : ℝ≥0∞) {d κ τ : ℝ} (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hRate : 12 * κ * Real.sqrt (infraredScale G.shell 0) ≤ 2 * τ)
    (hC : ∀ (l : Fin 3) (t : Bool),
      ‖c l (referenceLatticeOrientedFlavor G (if t then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) *
          Weak51.packet9InitialDensity G g (if t then 1 else -1))‖ₑ ≤ C) :
    let s := infraredScale G.shell 0
    let w := packet7InitialRadius G / 2
    jointSectorMass (Item5Expansion.positiveWords
      (routeBSourceEndpoint 1 (routeBReferencePhaseZeroOrderedSource G b g c W))) κ d s f m ≤
      if hf : 2 ≤ f ∧ m ≤ 1 then
        (ENNReal.ofReal (w^2 * s^(((m+1 : ℕ) : ℝ)-2)) *
          ((m+1).factorial : ℝ≥0∞) * C^(m+1)) * ENNReal.ofReal ((d*s/w)^f) *
          ((3 : ℝ≥0∞)^(m+1) * routeBReferenceSampledSourceRows G b τ (m+1) f hf.1 (W f (m+1) hf.1))
      else 0 := by
  classical
  intro s w
  unfold jointSectorMass
  refine iSup_le fun u => ?_
  simp only [List.ofFn_succ, Item5Expansion.positiveWords, routeBSourceEndpoint, List.length_ofFn,
    one_pow, one_mul]
  split_ifs with hm hh
  · let P := (ENNReal.ofReal (w^2 * s^(((m+1 : ℕ) : ℝ)-2)) *
        ((m+1).factorial : ℝ≥0∞) * C^(m+1)) * ENNReal.ofReal ((d*s/w)^f)
    apply le_trans _ (le_of_eq (congrArg (P * ·)
      (routeB_orderedSectorSum_sampled G b τ f m hh.1 (W f (m+1) hh.1) u)))
    simp only [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun e => ?_
    let row (a : Fin f → JetLeg) (x : Fin f → Pt) :=
      ENNReal.ofReal
        (‖routeBReferencePhaseZeroOrderedSource G b g c W (e.val 0, List.ofFn (e.val ∘ Fin.succ))
          f a x‖ * (d^f / f.factorial) * s^(-engineeringDimension f (m+1)) *
          s^jetWordOrder a * Real.exp (κ * conditionalRGPositionTreeLength s
            (Fin.append x (anchor ∘ e.val))))
    have hSupport : Function.support (fun a => ∑' x, row a x) ⊆
        {a | ∀ i, (a i).2 = JetMultiIndex.zero} := by
      intro a ha
      by_contra hbad
      change ¬ (∀ i, (a i).2 = JetMultiIndex.zero) at hbad
      apply ha
      simp [row, routeBReferencePhaseZeroOrderedSource, hbad]
    refine (le_of_eq (tsum_subtype_eq_of_support_subset hSupport).symm).trans ?_
    refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x => ?_
    let Ix := Σ n : ℕ, Fin n → CoefficientRgEdge
    let Bound (l : Ix) (e₀ : PosWord) : Prop :=
      let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a.val i).1)
      let y i := Sum.elim x (anchor ∘ l.2) (nativeUVC3LatticeSlots f l.1 hh.1 i) -
        x ⟨0, by omega⟩
      ENNReal.ofReal (‖routeBReferencePhaseZeroOrderedSource G b g c W e₀ f a.val x‖ *
        (d^f / f.factorial) * s^(-engineeringDimension f l.1) * s^jetWordOrder a.val *
          Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ l.2)))) ≤
      (ENNReal.ofReal (w^2 * s^((l.1 : ℝ)-2)) * (l.1.factorial : ℝ≥0∞) * C^l.1) *
        ENNReal.ofReal ((d*s/w)^f) *
        (referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y i)) *
          ∑ χ, ‖routeBReferenceMixedSample G f l.1 hh.1 b (W f l.1 hh.1 χ α) y‖ₑ)
    let e₀ : PosWord := (e.val 0, List.ofFn (e.val ∘ Fin.succ))
    let index (l : List CoefficientRgEdge) : Ix := ⟨l.length, l.get⟩
    have h : Bound (index (e₀.1 :: e₀.2)) e₀ :=
      routeBReferencePhaseZeroOrderedSource_weighted_enorm_le_of_amplitudes G b g c W
        e₀ f hh.1 a.val x C hd hκ hRate hC
    have he : e₀.1 :: e₀.2 = List.ofFn e.val := List.ofFn_succ.symm
    have hi : index (List.ofFn e.val) = ⟨m+1, e.val⟩ :=
      Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn e.val i)
    rw [he, hi] at h
    exact h
  · have hf : ¬ 2 ≤ f := fun hf => hh ⟨hf, hm⟩
    simp [routeBReferencePhaseZeroOrderedSource, hf]
  all_goals simp only [norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero, zero_le]

end TiltedIsing.Impl.RG.Packet3
