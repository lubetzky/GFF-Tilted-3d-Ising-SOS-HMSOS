-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackAllDepth
public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeInputs
import all TiltedIsing.Impl.RG.RouteBReferenceNativeProbeInputs
import all TiltedIsing.Impl.RG.RouteBReferenceNativeIncomingMarked
import all TiltedIsing.Impl.RG.RouteBReferenceNativeTrackAllDepth
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Native probe inputs on the concrete restored track -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The marked word read returns to the uncalibrated native units by
one scalar factor on the whole incoming column. -/
private theorem uncalibratedNativeWord_hasSum_of_calibrated
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (t : ℝ)
    [Fact (0 < packet7InitialRadius D/2*t)]
    (hq : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    {I : Fin 2 → Type*} (M : NativePositionWordLabels I)
    (U : ∀ l, VectorMeasure ((Fin (M.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (read : Alg (irDim (packet7InitialRadius D) t) →ₗ[ℂ] ℂ) :
    let D₀ := packet7InitialRadius D
    let T := D₀/2*t
    let a : ℂ := (Real.sqrt ((D₀/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Q := nativeReceivingLowModeProjection D₀ t j
    let q := packet7C3ComplexOutgoingDensity D g 0 w
    HasSum (fun l => read (nativeSuccessorPairedJetWord D₀ t T a
      (M.colors 1 l) (M.directions 1 l) (U l))) (read (Q (nativeCalibratedInsertion D g w t j))) →
    HasSum (fun l => read (nativeSuccessorPairedJetWord D₀ t T a
      (M.colors 1 l) (M.directions 1 l) (q • U l)))
      (read (Q (nativePositionTorusTrackTarget D g w 0 j t 1))) := by
  intro c T a Q q h
  have hX : q • nativeCalibratedInsertion D g w t j = nativePositionTorusTrackTarget D g w 0 j t 1 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [nativeCalibratedInsertion, nativePositionTorusTrackTarget, h10, ite_false,
      zero_add, q, smul_smul, mul_inv_cancel₀ hq, one_smul]
  have hqRead := h.mul_left q
  have hTarget : read (Q (nativePositionTorusTrackTarget D g w 0 j t 1)) =
      q * read (Q (nativeCalibratedInsertion D g w t j)) := by
    rw [← hX, map_smul, map_smul, smul_eq_mul]
  rw [hTarget]
  refine hqRead.congr_fun fun l => ?_
  let : IsFiniteMeasure (U l).variation := complexMeasure_isFiniteMeasure_variation _
  rw [routeB_pairedJetWord_smul, map_smul, smul_eq_mul]

private theorem joinedTrackProbeRead {I J : Fin 2 → Type}
    (O : NativePositionWordLabels I) (M : NativePositionWordLabels J)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (t : ℝ)
    [Fact (0 < packet7InitialRadius D/2*t)]
    (hq : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (u₀ : ∀ l, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u₁ : ∀ l, VectorMeasure ((Fin (M.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*t
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Q := nativeReceivingLowModeProjection c t j
    let X (m : Fin 2) := nativePositionTorusTrackTarget D g w 0 j t m
    let q := packet7C3ComplexOutgoingDensity D g 0 w
    let L := nativeColumnLabels O M
    let U := nativeColumnWords O M u₀ (q • u₁)
    (∀ read : Alg (irDim c t) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
      HasSum (fun l => read (nativeSuccessorPairedJetWord c t T a
        (O.colors 0 l) (O.directions 0 l) (u₀ l))) (read (Q (X 0)))) →
    (∀ read : Alg (irDim c t) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
      HasSum (fun l => read (nativeSuccessorPairedJetWord c t T a
        (M.colors 1 l) (M.directions 1 l) (u₁ l))) (read (Q (nativeCalibratedInsertion D g w t j)))) →
    ∀ m z, HasSum (fun l => (basis _).coord z (Q (nativeSuccessorPairedJetWord c t T a
      (L.colors m l) (L.directions m l) (U m l)))) ((basis _).coord z (Q (X m))) := by
  intro c T a Q X q L U hOrd hMark m
  fin_cases m
  · exact maskedNativeCoordinates_of_reads c t j _ _ hOrd
  · refine maskedNativeCoordinates_of_reads c t j _ _ fun read hMask => ?_
    exact uncalibratedNativeWord_hasSum_of_calibrated D g w j t hq M u₁ read (hMark read hMask)

private theorem joinedTrackProbeEvent {I J : Fin 2 → Type}
    (O : NativePositionWordLabels I) (M : NativePositionWordLabels J)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hq : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (u₀ : ℝ → ∀ l, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u₁ : ℝ → ∀ l, VectorMeasure ((Fin (M.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : NativePositionWords (nativeColumnLabels O M)) :
    let c := packet7InitialRadius D
    let T (t : ℝ) := c/2*t
    let R := ((2 : ℝ)^j)⁻¹
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let X (t : ℝ) (m : Fin 2) := nativePositionTorusTrackTarget D g w 0 j t m
    let q := packet7C3ComplexOutgoingDensity D g 0 w
    let L := nativeColumnLabels O M
    let U (t : ℝ) := nativeColumnWords O M (u₀ t) (q • u₁ t)
    (∀ m l k, (L.directions m l k).length ≤ 2) →
    (∀ m, nativeJetPlaneFamilyMass (L.degree m) κ ρ R R (L.directions m) (V m) < ⊤) →
    (∀ m, Tendsto (fun t => nativeJetFamilyMassAt (L.degree m) (T t) κ ρ R R
      (L.directions m) (U t m - V m)) atTop (𝓝 0)) →
    (∀ᶠ t in atTop, ∀ (hT : 0 < T t), letI : Fact (0 < T t) := ⟨hT⟩
      let Q := nativeReceivingLowModeProjection c t j
      ∀ read : Alg (irDim c t) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c t (T t) a
          (O.colors 0 l) (O.directions 0 l) (u₀ t l))) (read (Q (X t 0)))) →
    (∀ᶠ t in atTop, ∀ (ht : 0 < t),
      letI : Fact (0 < T t) := ⟨mul_pos (packet7InitialRadius_half_pos D) ht⟩
      let Q := nativeReceivingLowModeProjection c t j
      ∀ read : Alg (irDim c t) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c t (T t) a
          (M.colors 1 l) (M.directions 1 l) (u₁ t l)))
          (read (Q (nativeCalibratedInsertion D g w t j)))) →
    ∀ᶠ t in atTop, ∀ ht : 0 < t,
      haveI : Fact (0 < T t) := ⟨mul_pos (packet7InitialRadius_half_pos D) ht⟩
      let Q := nativeReceivingLowModeProjection c t j
      (∀ m l, IsFiniteMeasure (U t m l).variation) ∧
      ∀ m z,
        let f (l : _) := (basis _).coord z (Q (nativeSuccessorPairedJetWord c t (T t) a
          (L.colors m l) (L.directions m l) (U t m l)))
        Summable (fun l => ‖f l‖) ∧ HasSum f ((basis _).coord z (Q (X t m))) := by
  intro c T R a X q L U hD hP hCmp hOrd hMark
  filter_upwards [masked_input_mass L hD D j κ ρ hκ hρ U V hP hCmp, hOrd, hMark] with
    t hMass h₀ h₁
  intro ht
  let : Fact (0 < T t) := ⟨mul_pos (packet7InitialRadius_half_pos D) ht⟩
  refine ⟨(hMass ht).1, fun m z => ⟨(hMass ht).2 m z, ?_⟩⟩
  exact joinedTrackProbeRead O M D g w j t hq (u₀ t) (u₁ t) (h₀ Fact.out) (h₁ ht) m z

/-- One native probe input at fixed prices and with fixed limiting plane words. -/
@[expose] def routeB_nativeProbeInputsAt
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (κ ρ B : ℝ)
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (V : NativePositionWords L) : Prop :=
    let c := packet7InitialRadius D
    let R := ((2 : ℝ)^j)⁻¹
    let T (t : ℝ) := c/2*t
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    ∃ U : ℝ → NativePositionWords L,
      (∀ m l k, (L.directions m l k).length ≤ 2) ∧
      nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (V 0) ≤ ENNReal.ofReal (B*‖g‖) ∧
      nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) (V 1) < ⊤ ∧
      (∀ m, Tendsto (fun t => nativeJetFamilyMassAt (L.degree m) (T t) κ ρ R R
        (L.directions m) (U t m - V m)) atTop (𝓝 0)) ∧
      ∀ᶠ t in atTop, ∀ ht : 0 < t,
        haveI : Fact (0 < T t) := ⟨mul_pos (packet7InitialRadius_half_pos D) ht⟩
        let Q := nativeReceivingLowModeProjection c t j
        (∀ m l, IsFiniteMeasure (U t m l).variation) ∧
        ∀ m z,
          let f (l : _) := (basis _).coord z (Q (nativeSuccessorPairedJetWord c t (T t) a
            (L.colors m l) (L.directions m l) (U t m l)))
          Summable (fun l => ‖f l‖) ∧ HasSum f
            ((basis _).coord z (Q (nativePositionTorusTrackTarget D g w 0 j t m)))

private theorem nativeProbeInputs_of_joinedColumns {I J : Fin 2 → Type}
    (O : NativePositionWordLabels I) (M : NativePositionWordLabels J)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (κ ρ B : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hq : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (u₀ : ℝ → ∀ l, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u₁ : ℝ → ∀ l, VectorMeasure ((Fin (M.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (v₀ : ∀ l, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (v₁ : ∀ l, VectorMeasure ((Fin (M.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hD₀ : ∀ l k, (O.directions 0 l k).length ≤ 2)
    (hD₁ : ∀ l k, (M.directions 1 l k).length ≤ 2) :
    let c := packet7InitialRadius D
    let T (t : ℝ) := c/2*t
    let R := ((2 : ℝ)^j)⁻¹
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let X (t : ℝ) (m : Fin 2) := nativePositionTorusTrackTarget D g w 0 j t m
    let q := packet7C3ComplexOutgoingDensity D g 0 w
    let L := nativeColumnLabels O M
    let V := nativeColumnWords O M v₀ (q • v₁)
    nativeJetPlaneFamilyMass (O.degree 0) κ ρ R R (O.directions 0) v₀ ≤ ENNReal.ofReal (B*‖g‖) →
    nativeJetPlaneFamilyMass (M.degree 1) κ ρ R R (M.directions 1) v₁ < ⊤ →
    Tendsto (fun t => nativeJetFamilyMassAt (O.degree 0) (T t) κ ρ R R (O.directions 0)
      (u₀ t - v₀)) atTop (𝓝 0) →
    Tendsto (fun t => nativeJetFamilyMassAt (M.degree 1) (T t) κ ρ R R (M.directions 1)
      (u₁ t - v₁)) atTop (𝓝 0) →
    (∀ᶠ t in atTop, ∀ (hT : 0 < T t), letI : Fact (0 < T t) := ⟨hT⟩
      let Q := nativeReceivingLowModeProjection c t j
      ∀ read : Alg (irDim c t) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c t (T t) a
          (O.colors 0 l) (O.directions 0 l) (u₀ t l))) (read (Q (X t 0)))) →
    (∀ᶠ t in atTop, ∀ (ht : 0 < t),
      letI : Fact (0 < T t) := ⟨mul_pos (packet7InitialRadius_half_pos D) ht⟩
      let Q := nativeReceivingLowModeProjection c t j
      ∀ read : Alg (irDim c t) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c t (T t) a
          (M.colors 1 l) (M.directions 1 l) (u₁ t l)))
          (read (Q (nativeCalibratedInsertion D g w t j)))) →
    routeB_nativeProbeInputsAt D g w j κ ρ B L V := by
  intro c T R a X q L V hOrdMass hMarkMass hOrdCmp hMarkCmp hOrdRead hMarkRead
  let U (t : ℝ) := nativeColumnWords O M (u₀ t) (q • u₁ t)
  have hScale := routeB_nativeColumnMass_tendsto_of_amplitude_limit (M.degree 1) (M.directions 1)
    T κ ρ R hκ.le (fun l => ⟨.inl ⟨0, M.positive 1 l⟩⟩) u₁ v₁
    (fun _ => q) q tendsto_const_nhds hMarkMass hMarkCmp
  have hD m : ∀ l k, (L.directions m l k).length ≤ 2 := by
    fin_cases m
    · exact hD₀
    · exact hD₁
  have hCmp m : Tendsto (fun t => nativeJetFamilyMassAt (L.degree m) (T t) κ ρ R R
      (L.directions m) (U t m - V m)) atTop (𝓝 0) := by
    fin_cases m
    · exact hOrdCmp
    · exact hScale.2
  have hP m : nativeJetPlaneFamilyMass (L.degree m) κ ρ R R (L.directions m) (V m) < ⊤ := by
    fin_cases m
    · exact hOrdMass.trans_lt ENNReal.ofReal_lt_top
    · exact hScale.1
  exact ⟨U, hD, hOrdMass, hScale.1, hCmp, joinedTrackProbeEvent O M D g w j κ ρ hκ hρ hq
    u₀ u₁ V hD hP hCmp hOrdRead hMarkRead⟩

private theorem nativeOrdinaryTrackTarget_eq_at_chirality
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (t : ℝ) :
    nativePositionTorusTrackTarget D g w 0 j t 0 =
      nativePositionTorusTrackTarget D g 1 0 j t 0 := by
  simp only [nativePositionTorusTrackTarget, ite_true]

/-- The ordinary and marked comparisons on the same receiving track
supply the exact incoming words for the signed native probe limits. -/
theorem routeB_nativeTrackProbeInputs_of_comparedTracks
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (κ ρ B : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hq : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (ordT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (ordP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hOrd : routeB_nativeOrdinaryTrackAt D g κ ρ B ordT ordP j)
    (hMark : routeB_nativeRestoredTrackAt D g w κ ρ ordP j) :
    let b := nativePositionOrdinaryTrackSeedLabels
    let O := (nativePositionTrackLabels b j).2
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativeColumnLabels O M
    let c := packet7InitialRadius D
    let R := ((2 : ℝ)^j)⁻¹
    let T (t : ℝ) := c/2*t
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let q := packet7C3ComplexOutgoingDensity D g 0 w
    let V := nativeColumnWords O M (nativePositionPlaneTrack b D g 1 0 ordP j 0)
      (q • routeB_nativeRestoredPlaneTrack D g w ordP j 1)
    routeB_nativeProbeInputsAt D g w j κ ρ B L V := by
  intro b O M L c R T a q V
  obtain ⟨_, hOrdMass, hOrdCmp, _, hOrdRead⟩ := hOrd
  obtain ⟨u, hDirs, hMarkMass, hMarkCmp, hMarkRead⟩ := hMark
  let u₀ := nativePositionTorusTrack b D g 0 ordT j
  let v₀ := nativePositionPlaneTrack b D g 1 0 ordP j
  let v₁ := routeB_nativeRestoredPlaneTrack D g w ordP j 1
  refine nativeProbeInputs_of_joinedColumns O M D g w j κ ρ B hκ hρ hq
    (fun t => u₀ t 0) u (v₀ 0) v₁ ?_ hDirs hOrdMass hMarkMass hOrdCmp hMarkCmp ?_ ?_
  · exact nativePositionTrackLabels_directions_length_le_two b (fun _ _ _ => Nat.zero_le _) j 0
  · as_aux_lemma =>
      filter_upwards [hOrdRead] with t ht
      intro hT Q read hMask
      rw [nativeOrdinaryTrackTarget_eq_at_chirality]
      exact ht hT read hMask
  · as_aux_lemma =>
      exact hMarkRead.mono fun _ h ht => (h ht).2

end TiltedIsing.Impl.Reference.Packet7R1
