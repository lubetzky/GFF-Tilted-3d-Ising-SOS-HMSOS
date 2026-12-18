-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSelectedSampledSeed
public import TiltedIsing.Impl.Reference.C3SeedNoReciprocalAlias
import TiltedIsing.Impl.Reference.C3SeedChiralitySupport
import TiltedIsing.Impl.Reference.C3SeedCommonVolume
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import TiltedIsing.Impl.RG.ReferencePlanarPhysicalMarkBound
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBalance
import Mathlib.Tactic

/-! # Separate flavor conservation for the sampled C.3 restart -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A positive-order coefficient with nonzero retained charge vanishes for the
actual geometric cutoff and volume estimates of the selected UV construction. -/
theorem packet7C3PlaneOrdinary_eq_zero_of_geometricLimits
    {K : Set ℝ} (hpos : K ⊆ Ioi 0)
    {f : ℕ} (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (U : K → Ici (1 : ℝ) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : K → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {A δ : ℝ≥0∞} (hA : A ≠ ⊤) (hδ : 0 < δ)
    (hCut : ∀ (w : K) (L : Ici (1 : ℝ)) top M,
      let hL := zero_lt_one.trans_le L.property
      letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
      (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
        (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 α j)) ≤
          A * (3/4 : ℝ≥0∞)^M)
    (hVolume : ∀ r ε, 0 < ε → ∀ᶠ L in (atTop : Filter (Ici (1 : ℝ))), ∀ w : K,
      VectorMeasure.etvDist (U w L r) (V w r) ≤ ε)
    (w : K) {r : ℕ} (hr : 0 < r) (ω : Bool)
    (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
    V w r = 0 := by
  let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  apply packet7C3PlaneCoefficient_eq_zero_of_retainedChiralityCharge (r := r) (q := 0)
    (by omega) w (hpos w.property) t 0 Fin.elim0 α j ω hα (fun L => U w L r) (V w r)
  · intro L hL
    let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
    exact packet7C3Seed_orderCutoff_tendsto_of_geometric (U w L) _
      hδ hA (hCut w L t) r
  · exact ENNReal.tendsto_nhds_zero.mpr fun ε hε =>
      (hVolume r ε hε).mono fun _ hL => hL w

private theorem seedLabel_charge (G : AdaptedInfraredCutoffData) {f : ℕ}
    (a : Fin f → Fin 4) (w : Fin 2) :
    let α := packet7C3SeedLabelEquiv G f (referenceTorus_jetToLabel ∘ a)
    let ω := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (w = 0)
      else !decide (w = 0)
    (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) =
      -(∑ i, referenceFlavorCharge (a i) w) := by
  intro α ω
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hPoint (b : Fin 4) (v : Fin 2) :
      let l := (packet7C3SeedLabelEquiv G f (fun _ => referenceTorus_jetToLabel b)) i
      let c := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (v = 0)
        else !decide (v = 0)
      (if l.1 = c then (if l.2 then (1 : ℤ) else -1) else 0) =
        -referenceFlavorCharge b v := by
    by_cases h : 0 < (referenceLatticeAdaptedMatrix G).det
    · fin_cases b <;> fin_cases v <;> simp [packet7C3SeedLabelEquiv, h,
        referenceTorus_jetToLabel, referenceFlavorCharge, jetKernelOneStepFlavorCharge,
        infraredLabelFlavor]
    · fin_cases b <;> fin_cases v <;> simp [packet7C3SeedLabelEquiv, h,
        referenceTorus_jetToLabel, referenceFlavorCharge, jetKernelOneStepFlavorCharge,
        infraredLabelFlavor]
  by_cases h : 0 < (referenceLatticeAdaptedMatrix G).det <;>
    simpa [α, ω, packet7C3SeedLabelEquiv, h] using hPoint (a i) w

/-- The color convention reverses the sign of the charge, and the chart
orientation permutes the two charge components. Thus the actual exterior
projection of the sampled endpoint preserves the separate flavor support. -/
theorem packet7C3PretrimEndpoint_referenceFlavorNeutral_of_chiralitySupport
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hν : ∀ f (α : Fin f → Bool × Bool) (ω : Bool),
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ν f α = 0) :
    (o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).ReferenceFlavorNeutral := by
  intro n a x ha
  apply JetKernel.ofRelative_support_pred (P := fun {_} a => (∑ i, referenceFlavorCharge (a i).1) = 0)
    _ _ _ _ n a x ha
  · intro m b π
    rw [show (∑ i, referenceFlavorCharge ((b ∘ π) i).1) =
      ∑ i, referenceFlavorCharge (b i).1 from Equiv.sum_comp π (fun i => referenceFlavorCharge (b i).1)]
  · intro m b y hb
    have he : ∃ w : Fin 2, (∑ i, referenceFlavorCharge (b i).1 w) ≠ 0 := by
      contrapose! hb
      funext w
      simpa only [Finset.sum_apply, Pi.zero_apply] using hb w
    obtain ⟨w,hw⟩ := he
    let α := referenceTorus_jetToLabel ∘ fun i => (b i).1
    let ω := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (w = 0) else !decide (w = 0)
    have hCharge := seedLabel_charge G (fun i => (b i).1) w
    have hz : packet7C3OrdinaryPhysicalCoefficients G ν (m+1) α = 0 := by
      unfold packet7C3OrdinaryPhysicalCoefficients
      rw [hν _ _ ω (hCharge.trans_ne (neg_ne_zero.mpr hw)), VectorMeasure.map_zero]
    have hMark : referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν)
        m (fun i => (b i).1) = 0 := by
      cases m with
      | zero => rfl
      | succ m =>
        rw [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure]
        split_ifs
        · rw [hz, VectorMeasure.map_zero]
        · rfl
    unfold referencePlanar_markRelative
    split_ifs
    · simp only [hMark, referencePlanar_sampledValue, VectorMeasure.integral_zero_vectorMeasure,
        integral_zero, mul_zero, zero_mul]
    · rfl

/-- The evaluated plane pin survives the position map and both label changes. -/
private theorem physicalEndpoint_finitePinned
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hFin : ∀ f α, IsFiniteMeasure (ν f α).variation)
    (hPin : ∀ n α, ∀ᵐ x ∂(ν (n+2) α).variation, x (.inl 0) = 0) :
    let N := packet7C3OrdinaryPhysicalCoefficients G ν
    ∀ n b, IsFiniteMeasure (referencePlanar_endpointMarks N n b).variation ∧
      ∀ᵐ x ∂(referencePlanar_endpointMarks N n b).variation, x 0 = 0 := by
  intro N n b
  cases n with
  | zero =>
    simp only [referencePlanar_endpointMarks, VectorMeasure.variation_zero]
    exact ⟨inferInstance, ae_zero.symm ▸ Filter.eventually_bot⟩
  | succ n =>
    let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
      (packet7C3PositionScale_pos G)).symm
    let V f α := ν f (packet7C3SeedLabelEquiv G f α)
    have h := referencePlanar_labelConversion_support V
      (fun f α => hFin f (packet7C3SeedLabelEquiv G f α))
      (fun k α _ => hPin k (packet7C3SeedLabelEquiv G (k+2) α)) n b
    let μ := referenceTorus_uvLimitMarkMeasure V n b
    have hMap : referencePlanar_endpointMarks N (n+1) b = μ.map (fun x => e ∘ x) :=
      referencePlanar_positionMap_labelConversion e V n b
    rw [hMap]
    let finiteMark : IsFiniteMeasure μ.variation := h.1
    exact ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_map_le,
      referencePlanar_positionMap_pin e (0 : Fin (n+2)) μ h.2⟩

/-- On the selected chart, the same evaluated UV measures and
kinetic normalization that supply the restart norm also give separate flavor
conservation and exact momentum support of the pretrim endpoint. The proof
uses the signed upper-band coefficients and the common root pin (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Selected_sampledOrdinarySeed_withFlavorNeutral
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S d D : ℝ, 0 < S ∧ 0 < d ∧ ∃ hD : 0 < D,
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let K := Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d)
      let hpos : K ⊆ Ioi 0 := fun _ h =>
        (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hD)).trans_le h.1
      ∃ η R C : ℝ, 0 < η ∧ 0 < R ∧ 0 < C ∧
        ∃ (V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ f (hf : 2 ≤ f) α,
          let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
          ∃ (U : K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (A δ : ℝ≥0∞), A ≠ ⊤ ∧ 0 < δ ∧
            (∀ (w : K) (L : {L : ℝ // 1 ≤ L}) top M,
              let hL := zero_lt_one.trans_le L.property
              letI _positiveL : Fact (0 < L.val) := ⟨hL⟩
              (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
                (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 α j)) ≤
                  A * (3/4 : ℝ≥0∞)^M) ∧
            (∀ r ε, 0 < ε → ∀ᶠ L in (atTop : Filter {L : ℝ // 1 ≤ L}), ∀ w : K,
              VectorMeasure.etvDist (U w L r) (V f hf α w r) ≤ ε)) ∧
        ∀ i, let G := packet7C3SelectedChart P i
          ∃ hs : packet7InitialRadius G / 2 ∈ K,
          ∀ g : ℂ, ‖g‖ ≤ R →
            let Q := packet7C3Parameters G
            let c := packet7InitialRadius G
            let w : K := ⟨c/2,hs⟩
            let u := g / (Q.discriminant : ℂ)
            let B f α r := if hf : 2 ≤ f then V f hf α w r else 0
            let z := Q.scalarRatio (GMT20Parameters.limitLocalValues c
              (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g))
            ∃ (hfinite : ∀ f α, (∑' r : ℕ, (u^(r+1) • B f α (r+1)).variation univ) ≠ ⊤),
              let ν f α := (packet7C3SeedPhysicalFactor G f : ℂ) •
                referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • B f α (r+1)) (hfinite f α)
              let A := packet7C3SampledOrdinarySeed G ν (1+z)
              (o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).ReferenceFlavorNeutral ∧
              (o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).ExactMomentumSupport
                (jetEnlargedSamplingRadius G 0) ∧
              A.IsIrrelevant ∧ A.normAt η ρ (s.val/2) ≤ ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨S,d,D,hS,hd,hD,H⟩ := packet7C3Selected_sampledOrdinarySeed support ρ hsupport hρ
  refine ⟨S,d,D,hS,hd,hD,?_⟩
  intro W s b P hS' K hpos
  obtain ⟨η,R,C,hη,hR,hC,V,hV,hSeed⟩ := H W s b P hS'
  obtain ⟨_,_,hCommon⟩ := packet7C3Seed_sameFamily_evaluatedVolume_of_geometricCutoff
    K isCompact_Icc hpos
  refine ⟨η,R,C,hη,hR,hC,V,hV,?_⟩
  intro i G
  obtain ⟨hs,hgSeed⟩ := hSeed i
  refine ⟨hs,?_⟩
  intro g hg Q c w u B z
  obtain ⟨hfinite,hIrr,hNorm⟩ := hgSeed g hg
  refine ⟨hfinite,?_⟩
  intro ν A
  have hNeutral : (o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).ReferenceFlavorNeutral := by
    apply packet7C3PretrimEndpoint_referenceFlavorNeutral_of_chiralitySupport
    intro f α ω hα
    suffices hB : ∀ r : ℕ, B f α (r+1) = 0 by
      dsimp only [ν]
      rw [referenceUV_sumCoefficients_eq_zero _ (hfinite f α)
        (fun r => by
          change u^(r+1) • B f α (r+1) = 0
          rw [hB r, smul_zero]), smul_zero]
    intro r
    by_cases hf : 2 ≤ f
    · let j : Fin f ⊕ Fin 0 := .inl ⟨0,by omega⟩
      obtain ⟨U,A,δ,hA,hδ,hCut,hVolume⟩ := hV f hf α
      simpa only [B,dite_eq_left hf] using
        packet7C3PlaneOrdinary_eq_zero_of_geometricLimits hpos α j U (V f hf α)
          hA hδ hCut hVolume w (Nat.zero_lt_succ r) ω hα
    · exact dite_eq_right hf
  have hFin (f : ℕ) (α : Fin f → Bool × Bool) : IsFiniteMeasure (ν f α).variation := by
    have h := referencePlanar_endpointSeries_finite _ (hfinite f α)
    dsimp only [ν]
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hPin (n : ℕ) (α : Fin (n+2) → Bool × Bool) :
      ∀ᵐ x ∂(ν (n+2) α).variation, x (.inl 0) = 0 := by
    have hf : 2 ≤ n+2 := by omega
    obtain ⟨U,A,δ,hA,hδ,hCut,hVolume⟩ := hV (n+2) hf α
    have h := (hCommon (n+2) hf α U (V (n+2) hf α) A δ hA hδ hCut hVolume w).2.1
    have hB (r : ℕ) : ∀ᵐ x ∂(B (n+2) α (r+1)).variation, x (.inl 0) = 0 := by
      have hRoot : (⟨0, by omega⟩ : Fin (n+2)) = 0 := Fin.ext rfl
      simpa only [B,dite_eq_left hf,hRoot] using h r
    dsimp only [ν]
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure
      (referenceTorus_sumCoefficients_ae (fun r => B (n+2) α (r+1)) (fun r => u^(r+1))
        (hfinite (n+2) α) _ hB) _
  have hMark := physicalEndpoint_finitePinned G ν hFin hPin
  exact ⟨hNeutral, packet7C3_pretrimEndpoint_exactMomentumSupport_of_flavorNeutral G
    (packet7C3OrdinaryPhysicalCoefficients G ν) (fun n b => (hMark n b).1)
    (fun n b => (hMark n b).2) hNeutral, hIrr, hNorm⟩

end TiltedIsing.Impl.Reference
