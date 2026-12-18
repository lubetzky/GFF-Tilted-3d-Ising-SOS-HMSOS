-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedLabelTerms
public import TiltedIsing.Impl.Reference.W4MarkedFlavorNeutral
public import TiltedIsing.Impl.Reference.W4B1Neutrality
public import TiltedIsing.Impl.Reference.C3QuarticSeedTestPairing
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import Mathlib.Tactic

/-! # The plane label sum of the raw marked seed (marked B1, one coupling)

For one selected chart and one coupling, the plane label sum of the marked position rows (the
contact label and the UV order labels, restricted to the fermion slots) represents the symbol of
`markedUVRaw G g w` on the strict adapted disc at conserved momenta
(`markedUVRaw_hasSum_planeLabels`).  The analytic inputs are the finiteness of the norms of the two
pieces of the seed (the bare contact read and the order sum) and the summability of the total
variations of the order measures; all three are chart-uniform on small couplings
(`markedUVRaw_pieces_normAt_lt_top_uniform` of `W4MarkedPiecesUniform`). -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The Euclidean norm is at most the momentum norm. -/
theorem norm_le_momentumNorm_marked (q : ℝ × ℝ) : ‖q‖ ≤ momentumNorm q := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, momentumNorm]
  constructor
  · rw [← Real.sqrt_sq_eq_abs q.1]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [← Real.sqrt_sq_eq_abs q.2]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Conserved physical momenta of a flavour neutral word have vanishing quasi-momentum. -/
theorem jetQuasiMomentum_eq_zero_of_conserved (G : AdaptedInfraredCutoffData) {n : ℕ}
    (β : Fin n → Fin 4) (p : Fin n → ℝ × ℝ) (hch : (∑ i, referenceFlavorCharge (β i)) = 0)
    (hcons : (∑ i, infraredPhysicalMomenta G.shell.p β p i) = 0) :
    jetQuasiMomentum β p = 0 := by
  have hcharge := referenceWordMomentum_eq_zero_of_flavorNeutral G.shell.p
    (fun i => (β i, JetMultiIndex.zero)) hch
  have hsplit (i : Fin n) : infraredPhysicalMomenta G.shell.p β p i =
      infraredSignedMomentum (β i) (G.shell.p (infraredLabelFlavor (β i))) +
        jetLabelSign (β i) • p i := by
    by_cases h : (β i).val % 2 = 0 <;>
      simp [infraredPhysicalMomenta, infraredSignedMomentum, jetLabelSign, h, add_comm]
  have htotal : (∑ i, infraredPhysicalMomenta G.shell.p β p i) =
      ∑ i, jetLabelSign (β i) • p i := by
    simp only [hsplit, Finset.sum_add_distrib]
    change jetWordMomentum G.shell.p (fun i => (β i, JetMultiIndex.zero)) + _ = _
    rw [hcharge, zero_add]
  show (∑ i, jetLabelSign (β i) • p i) = 0
  rw [← htotal]
  exact hcons

/-- The raw marked position rows coincide with the order measures of the raw marked seed. -/
theorem markedUVPositionSeed_inr_eq (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (f : ℕ)
    (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) (r : ℕ) :
    markedUVPositionSeed G g w 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩) =
      markedUVOrderMeasures G w (g / ((packet7C3Parameters G).discriminant : ℂ)) r f β := by
  rw [markedUVOrderMeasures_of_pos G w _ r f hf β, markedUVPositionSeed_word]
  rfl

/-- The plane label term vanishes when the degree of the label is not the number of slots read. -/
theorem planeLabelTerm_of_deg_ne {I : Type*} (D : AdaptedInfraredCutoffData) (deg : I → ℕ)
    (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
    (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ) (N : ℕ) (ℓ : I)
    (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) (h : deg ℓ ≠ N) :
    planeLabelTerm D deg col dirs U N ℓ β p = 0 := by
  unfold planeLabelTerm
  exact dite_eq_right h

/-- The bare contact family at the degree two. -/
theorem markedUVBare_two (G : AdaptedInfraredCutoffData) (w : ℤˣ) (β : Fin 2 → Bool × Bool) :
    markedUVBare G w 2 β = if β = nativePositionLocalPairColors (decide (w = 1)) then
      VectorMeasure.dirac 0 (markedUVSeedSourceFactor G) else 0 := rfl

/-- **The plane label sum of the raw marked seed at a neutral word.**  For a neutral even word of
conserved momenta in the strict adapted disc, the plane label sum of the marked position rows
represents the symbol of `markedUVRaw`. -/
theorem markedUVRaw_hasSum_planeLabels_of_neutral
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (hbare : (markedUVRead G (markedUVBare G w)).normAt 0 1 (infraredScale G.shell 0) < ⊤)
    (hord : (∑' r : ℕ, (markedUVRead G (markedUVOrderMeasures G w
      (g / ((packet7C3Parameters G).discriminant : ℂ)) r)).normAt 0 1
        (infraredScale G.shell 0)) < ⊤)
    (hmass : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool),
      (∑' r : ℕ, (markedUVPositionSeed G g w 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩)).variation univ) ≠ ⊤)
    (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (G.A (p i)) < 2 * infraredScale G.shell 0)
    (hcons : (∑ i, infraredPhysicalMomenta G.shell.p β p i) = 0)
    (hev : Even (d + 2)) (hbal : InfraredBalancedLabels β)
    (hch : (∑ i, referenceFlavorCharge (β i)) = 0) :
    HasSum (fun l : MarkedUVPositionIndex 1 =>
      (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) *
        planeLabelTerm G ((markedUVPositionLabels G w).degree 1)
          ((markedUVPositionLabels G w).colors 1) ((markedUVPositionLabels G w).directions 1)
          (fun l => (markedUVPositionSeed G g w 1 l).map
            (fermionRestrict ((markedUVPositionLabels G w).degree 1 l) 1)) (d + 2) l β p)
      ((markedUVRaw G g w).symbol (d + 1) β p) := by
  classical
  have hf2 : 2 ≤ d + 2 := by omega
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  let u := g / ((packet7C3Parameters G).discriminant : ℂ)
  have hcharge : jetWordMomentum G.shell.p (fun i => (β i, JetMultiIndex.zero)) = 0 :=
    referenceWordMomentum_eq_zero_of_flavorNeutral G.shell.p _ hch
  have hq : ∀ i, ‖p i‖ ≤ jetEnlargedSamplingRadius G 0 := fun i =>
    (norm_le_momentumNorm_marked (p i)).trans
      (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt G 0 _ (hp i)).le
  have hzero := jetQuasiMomentum_eq_zero_of_conserved G β p hch hcons
  have hdeg : 2 ≤ d + 1 + 1 ∧ Even (d + 1 + 1) ∧ InfraredBalancedLabels β := ⟨hf2, hev, hbal⟩
  -- the kernel side
  have hsym : (markedUVRaw G g w).symbol (d + 1) β p =
      (markedUVRead G (markedUVBare G w)).symbol (d + 1) β p +
      ∑' r : ℕ, (markedUVRead G (markedUVOrderMeasures G w u r)).symbol (d + 1) β p := by
    rw [markedUVRaw_eq_bare_add]
    have hordFin : (JetKernel.tsum fun r => markedUVRead G (markedUVOrderMeasures G w u r)).FiniteAt
        0 1 (infraredScale G.shell 0) := (JetKernel.tsum_normAt_le _ 0 1 _).trans_lt hord
    rw [JetKernel.FiniteAt.symbol_add hbare hordFin le_rfl one_pos hσ d β p,
      JetKernel.symbol_tsum_of_sum_normAt_lt_top _ le_rfl one_pos hσ hord d β p]
  have hbareSym := markedUVRead_symbol_eq_planeFourier G (markedUVBare G w) (d + 1) β p
    (fun b => (markedUVBare_pinned G w _ b).1) (fun b => (markedUVBare_pinned G w _ b).2)
    hdeg hcharge hq hzero
  have hordSym (r : ℕ) := markedUVRead_symbol_eq_planeFourier G (markedUVOrderMeasures G w u r)
    (d + 1) β p (fun b => (markedUVOrderMeasures_pinned G w u r _ b).1)
    (fun b => (markedUVOrderMeasures_pinned G w u r _ b).2) hdeg hcharge hq hzero
  -- the label side
  let F : MarkedUVPositionIndex 1 → ℂ := fun l =>
    (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) *
      planeLabelTerm G ((markedUVPositionLabels G w).degree 1)
        ((markedUVPositionLabels G w).colors 1) ((markedUVPositionLabels G w).directions 1)
        (fun l => (markedUVPositionSeed G g w 1 l).map
          (fermionRestrict ((markedUVPositionLabels G w).degree 1 l) 1)) (d + 2) l β p
  have hcontact : F (Sum.inl ()) = (markedUVRead G (markedUVBare G w)).symbol (d + 1) β p := by
    rw [hbareSym]
    change (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) * planeLabelTerm G
        ((markedUVPositionLabels G w).degree 1) ((markedUVPositionLabels G w).colors 1)
        ((markedUVPositionLabels G w).directions 1)
        (fun l => (markedUVPositionSeed G g w 1 l).map
          (fermionRestrict ((markedUVPositionLabels G w).degree 1 l) 1)) (d + 2)
        (Sum.inl ()) β p = _
    congr 1
    by_cases hd0 : d = 0
    · subst hd0
      have : IsFiniteMeasure (markedUVPositionSeed G g w 1 (Sum.inl ())).variation := by
        rw [markedUVPositionSeed_contact, VectorMeasure.variation_dirac]
        exact Measure.smul_finite _ enorm_ne_top
      refine (planeLabelTerm_restrict_self G ((markedUVPositionLabels G w).degree 1)
        ((markedUVPositionLabels G w).colors 1) (fun l => markedUVPositionSeed G g w 1 l)
        (Sum.inl ()) β p).trans ?_
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1
      change (if (fun y : Fin 2 => planeColourOfLabel G (β (π y))) =
          nativePositionLocalPairColors (decide (w = 1)) then
        ∫ᵛ x, planeOrdinaryPhase G (β ∘ π) (p ∘ π) (fermionRestrict 2 1 x)
          ∂[ContinuousLinearMap.mul ℝ ℂ; markedUVPositionSeed G g w 1 (Sum.inl ())] else 0) =
        ∫ᵛ x, planeOrdinaryPhase G (β ∘ π) (p ∘ π) (fermionRestrict 2 1 x)
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            markedUVBare G w 2 (fun y : Fin 2 => planeColourOfLabel G (β (π y)))]
      rw [markedUVBare_two]
      by_cases hc : (fun y : Fin 2 => planeColourOfLabel G (β (π y))) =
          nativePositionLocalPairColors (decide (w = 1))
      · rw [ite_eq_left hc, ite_eq_left hc, markedUVPositionSeed_contact]
        rfl
      · rw [ite_eq_right hc, ite_eq_right hc, VectorMeasure.integral_zero_vectorMeasure]
    · have hne : (markedUVPositionLabels G w).degree 1 (Sum.inl ()) ≠ d + 2 := by
        change 2 ≠ d + 2
        omega
      have h1 : planeLabelTerm G ((markedUVPositionLabels G w).degree 1)
          ((markedUVPositionLabels G w).colors 1) ((markedUVPositionLabels G w).directions 1)
          (fun l => (markedUVPositionSeed G g w 1 l).map
            (fermionRestrict ((markedUVPositionLabels G w).degree 1 l) 1)) (d + 2)
          (Sum.inl ()) β p = 0 := by
        unfold planeLabelTerm
        exact dite_eq_right hne
      rw [h1]
      symm
      refine Finset.sum_eq_zero fun π _ => ?_
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
      have hB : markedUVBare G w (d'.succ + 1 + 1) (fun y => planeColourOfLabel G (β (π y))) = 0 := by
        simp [markedUVBare]
      rw [hB, VectorMeasure.integral_zero_vectorMeasure, mul_zero]
  have hordPart : HasSum (F ∘ Sum.inr)
      (∑' r : ℕ, (markedUVRead G (markedUVOrderMeasures G w u r)).symbol (d + 1) β p) := by
    let F₀ : {f : ℕ // 2 ≤ f ∧ Even f} := ⟨d + 2, hf2, hev⟩
    let ι : ℕ × (Fin (d + 2) → Bool × Bool) → NativeUVMarkedIndex := fun x => ⟨F₀, x⟩
    have hι : Function.Injective ι := fun a b h => eq_of_heq (Sigma.mk.inj h).2
    have hsupp : ∀ ℓ ∉ Set.range ι, (F ∘ Sum.inr) ℓ = 0 := by
      intro ℓ hℓ
      have hne : (markedUVPositionLabels G w).degree 1 (Sum.inr ℓ) ≠ d + 2 := by
        intro h
        apply hℓ
        obtain ⟨⟨f, hf⟩, x⟩ := ℓ
        have : f = d + 2 := h
        subst this
        exact ⟨x, rfl⟩
      have h0 := planeLabelTerm_of_deg_ne G ((markedUVPositionLabels G w).degree 1)
        ((markedUVPositionLabels G w).colors 1) ((markedUVPositionLabels G w).directions 1)
        (fun l => (markedUVPositionSeed G g w 1 l).map
          (fermionRestrict ((markedUVPositionLabels G w).degree 1 l) 1)) (d + 2)
        (Sum.inr ℓ) β p hne
      change (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) * planeLabelTerm G
        ((markedUVPositionLabels G w).degree 1) ((markedUVPositionLabels G w).colors 1)
        ((markedUVPositionLabels G w).directions 1)
        (fun l => (markedUVPositionSeed G g w 1 l).map
          (fermionRestrict ((markedUVPositionLabels G w).degree 1 l) 1)) (d + 2)
        (Sum.inr ℓ) β p = 0
      rw [h0, mul_zero]
    rw [← hι.hasSum_iff hsupp]
    let pc (π : Equiv.Perm (Fin (d + 2))) : Fin (d + 2) → Bool × Bool :=
      fun y => planeColourOfLabel G (β (π y))
    let M (x : ℕ × (Fin (d + 2) → Bool × Bool)) : VectorMeasure ((Fin (d + 2) ⊕ Fin 1) → ℝ × ℝ) ℂ :=
      markedUVPositionSeed G g w 1 (Sum.inr (ι x))
    have hM (x : ℕ × (Fin (d + 2) → Bool × Bool)) :
        M x = markedUVOrderMeasures G w u x.1 (d + 2) x.2 :=
      markedUVPositionSeed_inr_eq G g w (d + 2) ⟨hf2, hev⟩ x.2 x.1
    have hMfin (x : ℕ × (Fin (d + 2) → Bool × Bool)) : IsFiniteMeasure (M x).variation := by
      rw [hM x]
      exact (markedUVOrderMeasures_pinned G w u x.1 (d + 2) x.2).1
    let Φ (π : Equiv.Perm (Fin (d + 2))) : ((Fin (d + 2) ⊕ Fin 1) → ℝ × ℝ) → ℂ := fun x =>
      planeOrdinaryPhase G (β ∘ π) (p ∘ π) (fermionRestrict (d + 2) 1 x)
    have hΦ (π : Equiv.Perm (Fin (d + 2))) : Measurable (Φ π) :=
      (measurable_planeOrdinaryPhase G _ _).comp (measurable_fermionRestrict (d + 2) 1)
    let S (π : Equiv.Perm (Fin (d + 2))) (x : ℕ × (Fin (d + 2) → Bool × Bool)) : ℂ :=
      (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) * ((π.sign : ℂ) *
        (if pc π = x.2 then ∫ᵛ y, Φ π y ∂[ContinuousLinearMap.mul ℝ ℂ; M x] else 0))
    have hterm (x : ℕ × (Fin (d + 2) → Bool × Bool)) :
        ((F ∘ Sum.inr) ∘ ι) x = ∑ π : Equiv.Perm (Fin (d + 2)), S π x := by
      have : IsFiniteMeasure (markedUVPositionSeed G g w 1 (Sum.inr (ι x))).variation :=
        hMfin x
      have key := planeLabelTerm_restrict_self G ((markedUVPositionLabels G w).degree 1)
        ((markedUVPositionLabels G w).colors 1) (fun l => markedUVPositionSeed G g w 1 l)
        (Sum.inr (ι x)) β p
      refine (congrArg (fun t => (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) * t) key).trans ?_
      rw [Finset.mul_sum]
      rfl
    have htest (π : Equiv.Perm (Fin (d + 2))) :
        HasSum (fun r : ℕ => ∫ᵛ y, Φ π y ∂[ContinuousLinearMap.mul ℝ ℂ; M (r, pc π)])
          (∑' r : ℕ, ∫ᵛ y, Φ π y ∂[ContinuousLinearMap.mul ℝ ℂ; M (r, pc π)]) := by
      have hμ : (∑' r : ℕ, (M (r, pc π)).variation univ) ≠ ⊤ := hmass (d + 2) ⟨hf2, hev⟩ (pc π)
      have hMass : (∑' r : ℕ, ∫⁻ y, ‖Φ π y‖ₑ ∂(M (r, pc π)).variation) ≠ ⊤ := by
        refine ne_top_of_le_ne_top hμ (ENNReal.tsum_le_tsum fun r => ?_)
        calc _ ≤ ∫⁻ y, 1 ∂(M (r, pc π)).variation := by
              refine lintegral_mono fun y => ?_
              rw [← ofReal_norm]
              exact (ENNReal.ofReal_le_ofReal (norm_planeOrdinaryPhase_le G _ _ _)).trans_eq
                ENNReal.ofReal_one
          _ = _ := by simp
      exact (packet7C3Seed_test_hasSum (fun r : ℕ => M (r, pc π)) hμ (Φ π) (hΦ π) hMass).summable.hasSum
    have hπ (π : Equiv.Perm (Fin (d + 2))) : HasSum (S π)
        ((packet7C3SeedPhysicalFactor G (d + 2) : ℂ) * ((π.sign : ℂ) *
          ∑' r : ℕ, ∫ᵛ y, Φ π y ∂[ContinuousLinearMap.mul ℝ ℂ; M (r, pc π)])) := by
      let g' : ℕ → ℕ × (Fin (d + 2) → Bool × Bool) := fun r => (r, pc π)
      have hg : Function.Injective g' := fun a b h => congrArg Prod.fst h
      have hgs : ∀ x ∉ Set.range g', S π x = 0 := by
        intro x hx
        have hne : pc π ≠ x.2 := fun h => hx ⟨x.1, Prod.ext rfl h⟩
        simp only [S, ite_eq_right hne, mul_zero]
      rw [← hg.hasSum_iff hgs]
      have h2 := (htest π).mul_left ((packet7C3SeedPhysicalFactor G (d + 2) : ℂ) * (π.sign : ℂ))
      have e1 : (S π ∘ g') = fun r => ((packet7C3SeedPhysicalFactor G (d + 2) : ℂ) *
          (π.sign : ℂ)) * ∫ᵛ y, Φ π y ∂[ContinuousLinearMap.mul ℝ ℂ; M (r, pc π)] := by
        funext r
        change (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) * ((π.sign : ℂ) *
          (if pc π = pc π then ∫ᵛ y, Φ π y ∂[ContinuousLinearMap.mul ℝ ℂ; M (r, pc π)] else 0)) = _
        rw [ite_eq_left rfl]
        ring
      rw [e1]
      convert h2 using 1
      ring
    have hall : HasSum (fun x => ∑ π : Equiv.Perm (Fin (d + 2)), S π x)
        (∑ π : Equiv.Perm (Fin (d + 2)), (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) *
          ((π.sign : ℂ) * ∑' r : ℕ, ∫ᵛ y, Φ π y ∂[ContinuousLinearMap.mul ℝ ℂ; M (r, pc π)])) :=
      hasSum_sum fun π _ => hπ π
    have hfun : ((F ∘ Sum.inr) ∘ ι) = fun x => ∑ π : Equiv.Perm (Fin (d + 2)), S π x :=
      funext hterm
    rw [hfun]
    convert hall using 1
    have h1 (r : ℕ) : (markedUVRead G (markedUVOrderMeasures G w u r)).symbol (d + 1) β p =
        (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) * ∑ π : Equiv.Perm (Fin (d + 2)),
          (π.sign : ℂ) * ∫ᵛ y, Φ π y ∂[ContinuousLinearMap.mul ℝ ℂ; M (r, pc π)] := by
      rw [hordSym r]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1
      rw [hM (r, pc π)]
    simp_rw [h1]
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun π _ => ((htest π).summable.mul_left (π.sign : ℂ)))]
    simp_rw [tsum_mul_left]
    rw [Finset.mul_sum]
  rw [hsym, ← hcontact]
  exact HasSum.sum (by simpa using hasSum_fintype (F ∘ Sum.inl)) hordPart

/-- A marked position row on a colour word of nonzero chirality charge is zero. -/
theorem markedUVPositionSeed_eq_zero_of_chirality (G : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (l : MarkedUVPositionIndex 1) (ω : Bool)
    (h : colourChiralityCharge ((markedUVPositionLabels G w).colors 1 l) ω ≠ 0) :
    markedUVPositionSeed G g w 1 l = 0 := by
  rcases l with ⟨⟩ | ⟨⟨f, hf⟩, r, β'⟩
  · exfalso
    exact h (nativePositionLocalPairColors_chirality (decide (w = 1)) ω)
  · rw [markedUVPositionSeed_inr_eq, markedUVOrderMeasures_of_pos G w _ r f hf β',
      markedUVOrders_succ_eq_zero_of_chirality G w f hf β' r ω h]
    exact smul_zero (M := ℂ) (A := VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) _

/-- The plane label term of a label whose measure vanishes on charged colours vanishes on
words of nonzero flavour charge. -/
theorem planeLabelTerm_restrict_eq_zero_of_charged {I : Type*} (D : AdaptedInfraredCutoffData)
    (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
    (M : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ) ℂ) (ℓ : I)
    [IsFiniteMeasure (M ℓ).variation]
    (hM : (∃ ω, colourChiralityCharge (col ℓ) ω ≠ 0) → M ℓ = 0)
    (β : Fin (deg ℓ) → Fin 4) (p : Fin (deg ℓ) → ℝ × ℝ)
    (hch : (∑ i, referenceFlavorCharge (β i)) ≠ 0) :
    planeLabelTerm D deg col (fun _ _ => [])
        (fun ℓ => (M ℓ).map (fermionRestrict (deg ℓ) 1)) (deg ℓ) ℓ β p = 0 := by
  classical
  rw [planeLabelTerm_restrict_self]
  refine Finset.sum_eq_zero fun π _ => ?_
  by_cases hc : (fun x => planeColourOfLabel D (β (π x))) = col ℓ
  · by_cases hcol : ∀ ω, colourChiralityCharge (col ℓ) ω = 0
    · exact (hch (flavorCharge_eq_zero_of_colourMatch D β π (col ℓ)
        (fun x => congrFun hc x) hcol)).elim
    · push Not at hcol
      rw [ite_eq_left hc, hM hcol, VectorMeasure.integral_zero_vectorMeasure, mul_zero]
  · rw [ite_eq_right hc, mul_zero]

/-- On a word of nonzero flavour charge every marked plane label term vanishes. -/
theorem markedUV_planeLabelTerm_eq_zero_of_charged (G : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ)
    (hch : (∑ i, referenceFlavorCharge (β i)) ≠ 0) (l : MarkedUVPositionIndex 1) :
    planeLabelTerm G ((markedUVPositionLabels G w).degree 1)
      ((markedUVPositionLabels G w).colors 1) ((markedUVPositionLabels G w).directions 1)
      (fun l => (markedUVPositionSeed G g w 1 l).map
        (fermionRestrict ((markedUVPositionLabels G w).degree 1 l) 1)) (d + 2) l β p = 0 := by
  have hM (l : MarkedUVPositionIndex 1) :
      (∃ ω, colourChiralityCharge ((markedUVPositionLabels G w).colors 1 l) ω ≠ 0) →
        markedUVPositionSeed G g w 1 l = 0 := fun ⟨ω, h⟩ =>
    markedUVPositionSeed_eq_zero_of_chirality G g w l ω h
  rcases l with ⟨⟩ | ⟨⟨f, hf⟩, r, β'⟩
  · by_cases hd : d = 0
    · subst hd
      have : IsFiniteMeasure (markedUVPositionSeed G g w 1 (Sum.inl ())).variation := by
        rw [markedUVPositionSeed_contact, VectorMeasure.variation_dirac]
        exact Measure.smul_finite _ enorm_ne_top
      exact planeLabelTerm_restrict_eq_zero_of_charged G ((markedUVPositionLabels G w).degree 1)
        ((markedUVPositionLabels G w).colors 1) (fun l => markedUVPositionSeed G g w 1 l)
        (Sum.inl ()) (hM _) β p hch
    · exact planeLabelTerm_of_deg_ne _ _ _ _ _ _ _ _ _ (by change 2 ≠ d + 2; omega)
  · by_cases hf' : f = d + 2
    · subst hf'
      have : IsFiniteMeasure
          (markedUVPositionSeed G g w 1 (Sum.inr ⟨⟨d + 2, hf⟩, r, β'⟩)).variation := by
        rw [markedUVPositionSeed_inr_eq]
        exact (markedUVOrderMeasures_pinned G w _ r (d + 2) β').1
      exact planeLabelTerm_restrict_eq_zero_of_charged G ((markedUVPositionLabels G w).degree 1)
        ((markedUVPositionLabels G w).colors 1) (fun l => markedUVPositionSeed G g w 1 l)
        (Sum.inr ⟨⟨d + 2, hf⟩, r, β'⟩) (hM _) β p hch
    · exact planeLabelTerm_of_deg_ne _ _ _ _ _ _ _ _ _ hf'

/-- **The plane label sum of the raw marked seed.**  On the strict adapted disc at conserved
momenta, the plane label sum of the marked position rows (the contact label and the UV order
labels, restricted to the fermion slots) represents the symbol of `markedUVRaw G g w`. -/
theorem markedUVRaw_hasSum_planeLabels
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (hbare : (markedUVRead G (markedUVBare G w)).normAt 0 1 (infraredScale G.shell 0) < ⊤)
    (hord : (∑' r : ℕ, (markedUVRead G (markedUVOrderMeasures G w
      (g / ((packet7C3Parameters G).discriminant : ℂ)) r)).normAt 0 1
        (infraredScale G.shell 0)) < ⊤)
    (hmass : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool),
      (∑' r : ℕ, (markedUVPositionSeed G g w 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩)).variation univ) ≠ ⊤)
    (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (G.A (p i)) < 2 * infraredScale G.shell 0)
    (hcons : (∑ i, infraredPhysicalMomenta G.shell.p β p i) = 0) :
    HasSum (fun l : MarkedUVPositionIndex 1 =>
      (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) *
        planeLabelTerm G ((markedUVPositionLabels G w).degree 1)
          ((markedUVPositionLabels G w).colors 1) ((markedUVPositionLabels G w).directions 1)
          (fun l => (markedUVPositionSeed G g w 1 l).map
            (fermionRestrict ((markedUVPositionLabels G w).degree 1 l) 1)) (d + 2) l β p)
      ((markedUVRaw G g w).symbol (d + 1) β p) := by
  classical
  by_cases hcond : Even (d + 2) ∧ InfraredBalancedLabels β ∧
      (∑ i, referenceFlavorCharge (β i)) = 0
  · exact markedUVRaw_hasSum_planeLabels_of_neutral G g w hbare hord hmass d β p hp hcons
      hcond.1 hcond.2.1 hcond.2.2
  · have hsym0 : (markedUVRaw G g w).symbol (d + 1) β p = 0 := by
      by_cases hch : (∑ i, referenceFlavorCharge (β i)) = 0
      · have hev : ¬ Even (d + 2) := fun hev =>
          hcond ⟨hev, infraredBalanced_of_flavorCharge_zero β hch, hch⟩
        exact JetKernel.symbol_eq_zero_of_not_supported _ _ _ _ (fun h => hev h.2.1)
      · exact (markedUVRaw_referenceFlavorNeutral G g w).symbol_eq_zero β p hch
    have hF0 (l : MarkedUVPositionIndex 1) :
        (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) *
          planeLabelTerm G ((markedUVPositionLabels G w).degree 1)
            ((markedUVPositionLabels G w).colors 1) ((markedUVPositionLabels G w).directions 1)
            (fun l => (markedUVPositionSeed G g w 1 l).map
              (fermionRestrict ((markedUVPositionLabels G w).degree 1 l) 1)) (d + 2) l β p = 0 := by
      by_cases hch : (∑ i, referenceFlavorCharge (β i)) = 0
      · have hev : ¬ Even (d + 2) := fun hev =>
          hcond ⟨hev, infraredBalanced_of_flavorCharge_zero β hch, hch⟩
        rw [planeLabelTerm_of_deg_ne _ _ _ _ _ _ _ _ _
          (fun h => hev (by rw [← h]; exact (markedUVPositionLabels G w).even 1 l)), mul_zero]
      · rw [markedUV_planeLabelTerm_eq_zero_of_charged G g w d β p hch l, mul_zero]
    rw [hsym0]
    simp only [hF0]
    exact hasSum_zero

end TiltedIsing.Impl.Reference.Packet7R1
