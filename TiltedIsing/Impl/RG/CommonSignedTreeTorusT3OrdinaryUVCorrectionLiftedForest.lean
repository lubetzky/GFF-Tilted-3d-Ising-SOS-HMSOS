-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLiftedCovarianceJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLiftedReceivingJet

/-! # The native tagged UV forest on one lifted section -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- An ordered receiving column with its native patch. Compatible
retained columns give the section coefficient and first exits. The
complete column stays in the second component if the spatial section
omits it or the specified plane label differs from the native label. -/
@[expose] noncomputable def uvTaggedLiftedReceivingJets
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (c : Fin 2) (α : Fin 4) (χ : Q[T]) (n : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) : Polynomial ℂ × Polynomial ℂ :=
  let o := physicalT3UVMatchedSiteLift T root
  let black := decide (c = 1)
  let ω := infraredLabelFlavor α
  let p := physicalT3OuterSiteLiftEquiv T c o (physicalT3_uvMatchedSiteLift_project T root) (q, γ)
  if torusFirstStepModeCoordinates p ∈ V ∧
      α = (if black then jetBlackLabel ω else jetWhiteLabel ω) then
    let term k := uvTaggedLiftedReceivingTerms G S O cut r root i q γ black ω χ k ix
    (uvCompensatorJet n (fun k => (term k).1), uvCompensatorJet n (fun k => (term k).2))
  else
    (0, Polynomial.C (physicalT3OuterSiteLine cut G.twist r c
      (o (rgBerezinCoordinateIndex T i)) (o q) γ) * uvTaggedNativeReceivingJet G S O n c q α χ)

/-- The receiving image and both physical mode projections stay attached
to the original ordered receiving slot. -/
theorem uvTaggedNativeReceivingJet_mul_image_eq_liftedJets
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (c : Fin 2) (α : Fin 4) (χ : Q[T]) (n : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let o := physicalT3UVMatchedSiteLift T root
    let split := uvTaggedLiftedReceivingJets G S O cut r root i q γ c α χ n ix
    Polynomial.C (physicalT3OuterSiteLine cut G.twist r c
      (o (rgBerezinCoordinateIndex T i)) (o q) γ) * uvTaggedNativeReceivingJet G S O n c q α χ =
      split.1 + split.2 := by
  intro o split
  let black := decide (c = 1)
  let ω := infraredLabelFlavor α
  let p := physicalT3OuterSiteLiftEquiv T c o (physicalT3_uvMatchedSiteLift_project T root) (q, γ)
  have hcolour : (if black then (1 : Fin 2) else 0) = c := by
    fin_cases c <;> rfl
  by_cases hp : torusFirstStepModeCoordinates p ∈ V ∧
      α = (if black then jetBlackLabel ω else jetWhiteLabel ω)
  · dsimp only [p, o, black, ω] at hp
    simp only [split, uvTaggedLiftedReceivingJets, ite_eq_left hp]
    have hc (a : ℂ) (f : ℕ → ℂ) :
        Polynomial.C a * uvCompensatorJet n f = uvCompensatorJet n (fun k => a * f k) := by
      simp only [uvCompensatorJet, Finset.mul_sum, Polynomial.C_mul_monomial]
    unfold uvTaggedNativeReceivingJet
    dsimp only
    rw [hc]
    apply uvCompensatorJet_eq_add_of_coeff
    intro k hk
    have hpos : torusFirstStepModeCoordinates
        (physicalT3OuterSiteLiftEquiv T (if black then 1 else 0) o
          (physicalT3_uvMatchedSiteLift_project T root) (q, γ)) ∈ V := by
      rw [hcolour]
      exact hp.1
    have he := uvTaggedReceivingImage_coeff_eq_liftedTerms G S O hO hM hC cut r root i q γ
      black ω χ hk ix hpos
    dsimp only at he
    rw [hcolour, ← hp.2] at he
    simpa only [uvTaggedNativeReceivingJet, uvCompensatorJet_coeff _ _ hk] using he
  · dsimp only [p, o, black, ω] at hp
    simp only [split, uvTaggedLiftedReceivingJets, ite_eq_right hp, zero_add, o]

/-- The signed polynomial of an original native row expressed on the
lifted physical section with the covariance and receiving complements. -/
@[expose] noncomputable def UVQuotientCutoff.taggedLiftedImageRowJet
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (v : QuotientWord T) (k : ↥F.orders) (h : UVNativeWordHistory F k v.1)
    (a : Fin (physicalT3OuterEmittedDegree h.val) → UVOutgoingImageAddress images) (n : ℕ)
    (window : Fin (Fintype.card X[T]) → Fin (Fintype.card X[T]) → ℕ →
      Finset (UVTaggedReleasedPairAddress T d))
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) : Polynomial ℂ :=
    let p := uvEmittingLabel h.val
    let l i := v.2 (Fin.cast h.property.2.2 i)
    let word := physicalTorusOuterWords h.val.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.val.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let forest := h.val.2.2.1.val
    let history := h.val.2.2.2.1.val
    let factor := ((k.val + 1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign history : ℂ)
    let endpoint (j : Fin (k.val + 1)) := physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E)) (h.val.1 j)
    let C i j := uvTaggedLiftedCovarianceJets G S O cut r out root (b i) (w j) n
      (window (b i) (w j)) ix
    let R i := uvTaggedLiftedReceivingJets G S O cut r root (p i).1 (out (a i).1).1 (a i).2.val
      (p i).2 (l i).1.1 (l i).2 n ix
    Polynomial.C (v.1.factorial : ℂ) *
        uvTestedForestPolynomial forest f.blackVertex f.whiteVertex history factor endpoint
          (fun i j => (C i j).1 + (C i j).2) (fun i => (R i).1 + (R i).2)

/-- Evaluate a native forest using physical lifted entries and receiving
jets, keeping all signed complements inside the original polynomial.
The tuple, selected lines, residual permutation, connected factorial,
Wick sign and exterior deletion sign come from the input address. -/
private theorem liftedForest_eq_at_address
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (v : QuotientWord T) (k : ↥F.orders) (h : UVNativeWordHistory F k v.1)
    (a : Fin (physicalT3OuterEmittedDegree h.val) → UVOutgoingImageAddress images) (n : ℕ)
    (window : Fin (Fintype.card X[T]) → Fin (Fintype.card X[T]) → ℕ →
      Finset (UVTaggedReleasedPairAddress T d))
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let o := physicalT3UVMatchedSiteLift T root
    let p := uvEmittingLabel h.val
    let l i := v.2 (Fin.cast h.property.2.2 i)
    let word := physicalTorusOuterWords h.val.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.val.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let forest := h.val.2.2.1.val
    let history := h.val.2.2.2.1.val
    let factor := ((k.val + 1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign history : ℂ)
    let endpoint (j : Fin (k.val + 1)) := physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E)) (h.val.1 j)
    let C i j := uvTaggedLiftedCovarianceJets G S O cut r out root (b i) (w j) n
      (window (b i) (w j)) ix
    let R i := uvTaggedLiftedReceivingJets G S O cut r root (p i).1 (out (a i).1).1 (a i).2.val
      (p i).2 (l i).1.1 (l i).2 n ix
    F.taggedNativeImageRowJet D β ξ hT G S O cut r out o v k h a n =
      Polynomial.C (v.1.factorial : ℂ) *
        uvTestedForestPolynomial forest f.blackVertex f.whiteVertex history factor endpoint
          (fun i j => (C i j).1 + (C i j).2) (fun i => (R i).1 + (R i).2) := by
  intro o p l word label role f b w forest history factor endpoint C R
  let image i := physicalT3OuterSiteLine cut G.twist r (p i).2
    (o (rgBerezinCoordinateIndex T (p i).1)) (o (out (a i).1).1) (a i).2.val
  let nativeReceiver i := uvTaggedNativeReceivingJet G S O n (p i).2
    (out (a i).1).1 (l i).1.1 (l i).2
  have hc (i j) : uvTaggedNativeCovarianceJet G S O cut r out n (b i) (w j) =
      (C i j).1 + (C i j).2 :=
    uvTaggedNativeCovarianceJet_eq_liftedJets G S O hO hM hC cut r out root (b i) (w j) n
      (window (b i) (w j)) ix
  have hr i : Polynomial.C (image i) * nativeReceiver i = (R i).1 + (R i).2 :=
    uvTaggedNativeReceivingJet_mul_image_eq_liftedJets G S O hO hM hC cut r root
      (p i).1 (out (a i).1).1 (a i).2.val (p i).2 (l i).1.1 (l i).2 n ix
  unfold UVQuotientCutoff.taggedNativeImageRowJet
  change Polynomial.C ((v.1.factorial : ℂ) * ∏ i, image i) *
      uvTestedForestPolynomial forest f.blackVertex f.whiteVertex history factor endpoint
        (fun i j => uvTaggedNativeCovarianceJet G S O cut r out n (b i) (w j)) nativeReceiver = _
  simp only [hc, ← hr, uvTestedForestPolynomial, map_mul, map_prod, Finset.prod_mul_distrib]
  ac_rfl

/-- The native row and its fixed-root lifted section evaluation have
identical compensator coefficients at every order. -/
theorem UVQuotientCutoff.taggedNativeImageRowJet_eq_liftedForest
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (v : QuotientWord T) (k : ↥F.orders) (h : UVNativeWordHistory F k v.1)
    (a : Fin (physicalT3OuterEmittedDegree h.val) → UVOutgoingImageAddress images) (n : ℕ)
    (window : Fin (Fintype.card X[T]) → Fin (Fintype.card X[T]) → ℕ →
      Finset (UVTaggedReleasedPairAddress T d))
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    F.taggedNativeImageRowJet D β ξ hT G S O cut r out
        (physicalT3UVMatchedSiteLift T root) v k h a n =
      F.taggedLiftedImageRowJet D β ξ hT G S O cut r out root v k h a n window ix :=
  liftedForest_eq_at_address D β ξ hT G S O hO hM hC cut r out root F v k h a n window ix

/-- The native signed coefficient on the original forest sections.
An ordinary multidegree selects the full labelled primitive tuple.
The compensator coefficient includes every distribution over the
selected lines, residual entries and ordered receiving jets. -/
theorem UVQuotientCutoff.taggedNativeImagePolynomial_mixedCoeff_eq_liftedForest
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) {images : Fin (2*d) → Finset Γ[T]}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    {ι : Type*} [DecidableEq ι] (tag : TorusFirstTreesInput T J[T,E] → ι)
    (W : UVJointImageWindow E images) (v : QuotientWord T) (α : Option ι →₀ ℕ) (n : ℕ)
    (window : Fin (Fintype.card X[T]) → Fin (Fintype.card X[T]) → ℕ →
      Finset (UVTaggedReleasedPairAddress T d))
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let o := physicalT3UVMatchedSiteLift T root
    let read (k : ↥F.orders) (h : UVNativeWordHistory F k v.1) :=
      ∑ a ∈ (W k.val h.val v).filter (fun a =>
        ∀ i, (out (a i).1).2 = decide (((uvEmittingLabel h.val) i).2 = 0)),
        F.taggedLiftedImageRowJet D β ξ hT G S O cut r out root v k h a n window ix
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n
      (fun z => (F.taggedNativeImagePolynomial D β ξ hT G S O cut r out o tag W v z).coeff α) 0 =
      ∑ k : ↥F.orders, ∑ a : UVNativeForestSection F k v.1,
        if physicalT3ChildTagCount (some ∘ tag ∘ a.1.val) = α then
          ∑ s : UVNativeForestSectionHistories a, (read k (a.history s)).coeff n
        else 0 := by
  dsimp only
  simp_rw [← F.taggedNativeImageRowJet_eq_liftedForest D β ξ hT G S O hO hM hC cut r out
    root _ _ _ _ n window ix]
  exact F.taggedNativeImagePolynomial_mixedCoeff_eq_forestJets D β ξ hT G S O hO hM cut r out
    (physicalT3UVMatchedSiteLift T root) tag W v α n

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
