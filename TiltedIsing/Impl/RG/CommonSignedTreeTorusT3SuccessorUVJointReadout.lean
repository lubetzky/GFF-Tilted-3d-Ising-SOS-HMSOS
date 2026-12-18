-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVJointImages
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientTaylorBinding
import Mathlib.Tactic

/-! # The joint UV image window as an input to the regular Gaussian evaluator -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T))
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Preserve the primitive tuple, balanced mask, tree and deletion history
while forgetting the intermediate Fourier tests. The image window uses
this history, so its geometry does not depend on a Fourier expansion. -/
@[expose] def uvNativeOutgoingHistory
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n) : PhysicalTorusOuterHistory J k 1 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => 0⟩

/-- A joint finite window of outgoing UV sites and images, at the
original history and absolute receiving word. -/
abbrev UVJointImageWindow {T : RGTorusShape} (E : Finset CoefficientRgEdge)
    {d : ℕ} (images : Fin (2 * d) → Finset Γ[T]) :=
  ∀ (k : ℕ) (h : PhysicalTorusOuterHistory J[T,E] (k + 1) 1), QuotientWord T →
    Finset (Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images)

/-- The finite native histories and receiving assignments of a
positive-degree raw UV word before taking a source derivative. -/
abbrev UVJointPointwiseAddress
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (F : UVQuotientCutoff T E) (G : CoefficientRgSampledPhysicalGrid T) (v : QuotientWord T) :=
  Σ k : ↥F.orders, {a : UVQuotientPointwiseAddress G F.inputs k.val //
    v.1 ≠ 0 ∧ physicalT3OuterSiteWord G a.1.val a.2 = v}

section JointSeed

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
variable {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
variable (G : CoefficientRgSampledPhysicalGrid T)
variable (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
variable {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
variable (o : Q[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
variable (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
variable {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
variable (W : UVJointImageWindow E images) (D₀ : Fin G.modes → ℂ)

/-- The inverse Fourier test at the exact ordered site word, with the
degree factorial for raw quotient coefficients. -/
@[expose] noncomputable def uvJointReceivingFactor
    (F : UVQuotientCutoff T E) (G : CoefficientRgSampledPhysicalGrid T) {v : QuotientWord T}
    (a : UVJointPointwiseAddress F G v) : ℂ :=
  (v.1.factorial : ℂ) * ∏ i, physicalT3AssignedSlotSiteCoefficient G
    (a.2.val.1.val.2.2.2.2 i) (a.2.val.2 i)

/-- The pointwise centered UV seed with a joint window inside each
primitive outgoing test. The source-independent kinetic insertion is
the one in the original independent evaluator. -/
@[expose] noncomputable def UVQuotientCutoff.jointPointwise
    (X : CoefficientRgFiniteSource E) (v : QuotientWord T) : ℂ :=
  (∑ a : UVJointPointwiseAddress F G v, uvJointReceivingFactor F G a *
    uvJointEmission D β ξ hT cut G S O r out o C a.2.val.1.val
      (W a.1.val (uvNativeOutgoingHistory a.2.val.1.val) v) X) +
    preparedDiagonalSiteCoefficient G D₀ [] v

/-- Retaining every outgoing tuple in the finite image windows gives
the earlier independently truncated UV seed, as a pointwise equality
before taking any source Taylor coefficient. -/
theorem UVQuotientCutoff.jointPointwise_univ
    (X : CoefficientRgFiniteSource E) (v : QuotientWord T) :
    F.jointPointwise D β ξ hT cut G S O r out o C
        (fun _ _ _ => Finset.univ : UVJointImageWindow E images) D₀ X v =
      F.pointwise D β ξ hT cut G.twist G C (uvRetainedImageMap G S O cut r out 0 o images) D₀ X v := by
  unfold UVQuotientCutoff.jointPointwise UVQuotientCutoff.pointwise
  congr 1
  let row (a : UVJointPointwiseAddress F G v) := uvJointReceivingFactor F G a *
    uvJointEmission D β ξ hT cut G S O r out o C a.2.val.1.val
      (images := images) Finset.univ X
  change (∑ a : UVJointPointwiseAddress F G v, row a) = _
  rw [Fintype.sum_sigma row, ← Finset.sum_coe_sort F.orders]
  apply Finset.sum_congr rfl
  intro k _
  unfold uvQuotientPointwiseAtOrder
  by_cases hv : v.1 = 0
  · rw [ite_eq_left hv]
    haveI hEmpty : IsEmpty {a : UVQuotientPointwiseAddress G F.inputs k.val //
        v.1 ≠ 0 ∧ physicalT3OuterSiteWord G a.1.val a.2 = v} :=
      ⟨fun a => a.property.1 hv⟩
    exact Fintype.sum_empty _
  · rw [ite_eq_right hv]
    let e : {a : UVQuotientPointwiseAddress G F.inputs k.val //
        v.1 ≠ 0 ∧ physicalT3OuterSiteWord G a.1.val a.2 = v} ≃
        {a : UVQuotientPointwiseAddress G F.inputs k.val //
          physicalT3OuterSiteWord G a.1.val a.2 = v} :=
      Equiv.subtypeEquivRight fun _ => and_iff_right hv
    refine Fintype.sum_equiv e _ _ ?_
    intro a
    change uvJointReceivingFactor F G ⟨k, a⟩ *
        uvJointEmission D β ξ hT cut G S O r out o C a.val.1.val
          (images := images) Finset.univ X = _
    let h := a.val.1.val
    let L := uvRetainedImageMap G S O cut r out 0 o images
    have hu := uvJointEmission_univ D β ξ hT cut G S O r out o C h (images := images) X
    refine (congrArg (uvJointReceivingFactor F G ⟨k, a⟩ * ·) hu).trans ?_
    change uvJointReceivingFactor F G ⟨k, a⟩ *
      physicalT3OuterEmissionAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) C L h = _
    rfl

/-- Evidence that every slot of the ordered word belongs to the
source set. An admitted word has one such label. -/
@[expose] def UVJointAdmittedWord (E : Finset CoefficientRgEdge) (w : SourceWord) :=
  {_u : Unit // ∀ i : Fin w.length, w.get i ∈ E}

noncomputable instance uvJointAdmittedWordFintype (E : Finset CoefficientRgEdge) (w : SourceWord) :
    Fintype (UVJointAdmittedWord E w) := by
  classical
  exact Subtype.fintype _

/-- The original Fourier tests, native source allocation and joint
image assignment, plus the prescribed residual diagonal. -/
abbrev UVJointFourierAtom (w : SourceWord) (v : QuotientWord T) :=
  (Σ a : UVJointPointwiseAddress F G v,
    UVJointAdmittedWord E w × (Fin w.length → Fin (a.1.val + 1)) ×
      ↥(W a.1.val (uvNativeOutgoingHistory a.2.val.1.val) v)) ⊕
    PreparedDiagonalOccurrence G w v

/-- The signed weight of one primitive UV history at the exact receiving
word, with its original source allocation and outgoing image tuple. -/
@[expose] noncomputable def uvJointPrimitiveWeight
    (w : SourceWord) (v : QuotientWord T) (a : UVJointPointwiseAddress F G v)
    (hw : ∀ i : Fin w.length, w.get i ∈ E)
    (owner : Fin w.length → Fin (a.1.val + 1))
    (b : Fin (physicalT3OuterEmittedDegree a.2.val.1.val) → UVOutgoingImageAddress images) : ℂ :=
  uvJointReceivingFactor F G a * uvAllocatedImageWeight D β ξ hT G S O cut r out 0 o images C
    (fun i => ⟨w.get i, hw i⟩) a.2.val.1.val owner b

/-- The sign and both factorials are those of the allocated UV
history. The receiving test uses the original Fourier coordinates. -/
@[expose] noncomputable def uvJointFourierAtomWeight
    (w : SourceWord) (v : QuotientWord T) : UVJointFourierAtom G F W w v → ℂ := by
  intro a
  rcases a with a | a
  · exact uvJointPrimitiveWeight D β ξ hT cut G S O r out o C F w v a.1
      a.2.1.property a.2.2.1 a.2.2.2.val
  · exact preparedDiagonalSiteWeight G D₀ a.val.1 a.val.2

private theorem jointPointwiseSummand_analytic (v : QuotientWord T)
    (a : UVJointPointwiseAddress F G v) :
    AnalyticAt ℂ (fun X => uvJointReceivingFactor F G a *
      uvJointEmission D β ξ hT cut G S O r out o C a.2.val.1.val
        (W a.1.val (uvNativeOutgoingHistory a.2.val.1.val) v) X) 0 := by
  exact analyticAt_const.mul (uvJointEmission_analytic D β ξ hT cut G S O r out o C _
    (W a.1.val (uvNativeOutgoingHistory a.2.val.1.val) v))

/-- The image restriction is finite and independent of the source
value, so the joint UV evaluator is analytic at the Taylor point. -/
theorem UVQuotientCutoff.jointPointwise_analytic (v : QuotientWord T) :
    AnalyticAt ℂ (fun X => F.jointPointwise D β ξ hT cut G S O r out o C W D₀ X v) 0 := by
  unfold UVQuotientCutoff.jointPointwise
  exact (Finset.univ.analyticAt_fun_sum (fun a _ =>
    jointPointwiseSummand_analytic D β ξ hT cut G S O r out o C F W v a)).add analyticAt_const

private theorem supportedWordTaylor {E : Finset CoefficientRgEdge} {L : Type*}
    (f : CoefficientRgFiniteSource E → ℂ) (hf : AnalyticAt ℂ f 0) (c : ℂ)
    (v : L) (w : SourceWord) (hw : ∀ i : Fin w.length, w.get i ∈ E) :
    physicalT3QuotientTaylorChild (fun X _ => c * f X) 0 (quotientSourceDirection E) w v =
      c * coefficientRgSourceTaylorReadout f (fun i => ⟨w.get i, hw i⟩) := by
  let word (i : Fin w.length) : E := ⟨w.get i, hw i⟩
  let dir (i : Fin w.length) : CoefficientRgFiniteSource E := Pi.single (word i) 1
  let g : CoefficientRgFiniteSource E → L → ℂ := fun X _ => c * f X
  have hg : AnalyticAt ℂ (fun X => g X v) 0 := analyticAt_const.mul hf
  have hDir : quotientSourceDirection E ∘ w.get = dir := by
    funext i
    exact dite_eq_left (hw i)
  change physicalT3QuotientTaylorChild g 0 (quotientSourceDirection E) w v =
    c * coefficientRgSourceTaylorReadout f word
  refine (quotientTaylor_eq_iterated v hg (quotientSourceDirection E) w).trans ?_
  change (w.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ w.length (c • f) 0
    (quotientSourceDirection E ∘ w.get) =
    c * ((w.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ w.length f 0 dir)
  rw [hDir, iteratedFDeriv_const_smul_apply hf.contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem unsupportedWordTaylor {E : Finset CoefficientRgEdge} {L : Type*}
    (g : CoefficientRgFiniteSource E → L → ℂ) (v : L)
    (hg : AnalyticAt ℂ (fun X => g X v) 0) (w : SourceWord)
    (hw : ¬ ∀ i : Fin w.length, w.get i ∈ E) :
    physicalT3QuotientTaylorChild g 0 (quotientSourceDirection E) w v = 0 := by
  push Not at hw
  obtain ⟨i, hi⟩ := hw
  have hDir : (quotientSourceDirection E ∘ w.get) i = 0 := dite_eq_right hi
  rw [quotientTaylor_eq_iterated v hg,
    (iteratedFDeriv ℂ w.length (fun X => g X v) 0).map_coord_zero i hDir, mul_zero]

private theorem jointTaylorSummand (w : SourceWord) (v : QuotientWord T)
    (a : UVJointPointwiseAddress F G v)
    (window : Finset (Fin (physicalT3OuterEmittedDegree a.2.val.1.val) → UVOutgoingImageAddress images)) :
    physicalT3QuotientTaylorChild (fun X (_ : QuotientWord T) => uvJointReceivingFactor F G a *
      uvJointEmission D β ξ hT cut G S O r out o C a.2.val.1.val window X)
        0 (quotientSourceDirection E) w v =
      ∑ hw : UVJointAdmittedWord E w, ∑ owner : Fin w.length → Fin (a.1.val + 1),
        ∑ b ∈ window, uvJointPrimitiveWeight D β ξ hT cut G S O r out o C F w v a
          hw.property owner b := by
  let h := a.2.val.1.val
  let f := uvJointEmission D β ξ hT cut G S O r out o C h window
  let c := uvJointReceivingFactor F G a
  have hf : AnalyticAt ℂ f 0 :=
    uvJointEmission_analytic D β ξ hT cut G S O r out o C h window
  change physicalT3QuotientTaylorChild (fun X _ => c * f X)
    0 (quotientSourceDirection E) w v = _
  by_cases hw : ∀ i : Fin w.length, w.get i ∈ E
  · let word (i : Fin w.length) : E := ⟨w.get i, hw i⟩
    have he := uvJointEmission_readout_eq_allocatedSum D β ξ hT cut G S O r out o C h window word
    refine (supportedWordTaylor f hf c v w hw).trans ((congrArg (c * ·) he).trans ?_)
    let h₀ : UVJointAdmittedWord E w := ⟨(), hw⟩
    haveI hUnique : Unique (UVJointAdmittedWord E w) :=
      ⟨⟨h₀⟩, fun i => Subtype.ext (Subsingleton.elim _ _)⟩
    let row (h' : UVJointAdmittedWord E w) :=
      ∑ owner : Fin w.length → Fin (a.1.val + 1), ∑ b ∈ window,
        uvJointPrimitiveWeight D β ξ hT cut G S O r out o C F w v a h'.property owner b
    change _ = ∑ h', row h'
    refine Eq.trans ?_ (Fintype.sum_unique row).symm
    simp only [row, Finset.mul_sum]
    rfl
  · haveI hEmpty : IsEmpty (UVJointAdmittedWord E w) := ⟨fun a => hw a.property⟩
    rw [Fintype.sum_empty]
    exact unsupportedWordTaylor _ v (analyticAt_const.mul hf) w hw

private theorem jointPointwiseTaylor_split (w : SourceWord) (v : QuotientWord T) :
    physicalT3QuotientTaylorChild (F.jointPointwise D β ξ hT cut G S O r out o C W D₀)
        0 (quotientSourceDirection E) w v =
      (∑ a : UVJointPointwiseAddress F G v,
        physicalT3QuotientTaylorChild (fun X (_ : QuotientWord T) => uvJointReceivingFactor F G a *
          uvJointEmission D β ξ hT cut G S O r out o C a.2.val.1.val
            (W a.1.val (uvNativeOutgoingHistory a.2.val.1.val) v) X)
          0 (quotientSourceDirection E) w v) + preparedDiagonalSiteCoefficient G D₀ w v := by
  let U := UVJointPointwiseAddress F G v
  let f (X : CoefficientRgFiniteSource E) (a : U) (_ : QuotientWord T) :=
    uvJointReceivingFactor F G a * uvJointEmission D β ξ hT cut G S O r out o C a.2.val.1.val
      (W a.1.val (uvNativeOutgoingHistory a.2.val.1.val) v) X
  let g (X : CoefficientRgFiniteSource E) (_ : QuotientWord T) := ∑ a : U, f X a v
  let diag (_ : CoefficientRgFiniteSource E) (v : QuotientWord T) :=
    preparedDiagonalSiteCoefficient G D₀ [] v
  let dir := quotientSourceDirection E
  have hf (a : U) : AnalyticAt ℂ (fun X => f X a v) 0 :=
    jointPointwiseSummand_analytic D β ξ hT cut G S O r out o C F W v a
  have hg : AnalyticAt ℂ (fun X => g X v) 0 := Finset.univ.analyticAt_fun_sum (fun a _ => hf a)
  have hd : AnalyticAt ℂ (fun X => diag X v) 0 := analyticAt_const
  have hAdd :
      physicalT3QuotientTaylorChild (fun X v => g X v + diag X v) 0 dir w v =
        physicalT3QuotientTaylorChild g 0 dir w v + physicalT3QuotientTaylorChild diag 0 dir w v := by
    rw [quotientTaylor_eq_iterated v (hg.add hd), quotientTaylor_eq_iterated v hg,
      quotientTaylor_eq_iterated v hd]
    have h := iteratedFDeriv_add_apply (i := w.length) hg.contDiffAt hd.contDiffAt
    exact (congrArg ((w.length.factorial : ℂ)⁻¹ * ·)
      (DFunLike.congr_fun h (dir ∘ w.get))).trans (mul_add _ _ _)
  have hDiag : physicalT3QuotientTaylorChild diag 0 dir w v =
      preparedDiagonalSiteCoefficient G D₀ w v := by
    cases w with
    | nil => simp [diag, physicalT3QuotientTaylorChild, sourceDirectionalDerivative]
    | cons e w =>
      rw [quotientTaylor_eq_iterated v hd]
      simp [diag, preparedDiagonalSiteCoefficient, iteratedFDeriv_succ_const]
  have hSum := foldTaylor_finite (Finset.univ : Finset U) f (fun _ _ => 1) v
    (fun a _ => hf a) dir w
  simp only [one_mul] at hSum
  change physicalT3QuotientTaylorChild g 0 dir w v = _ at hSum
  have hEval :
      physicalT3QuotientTaylorChild (F.jointPointwise D β ξ hT cut G S O r out o C W D₀)
        0 dir w v = physicalT3QuotientTaylorChild (fun X v => g X v + diag X v) 0 dir w v := by
    rw [quotientTaylor_eq_iterated v (F.jointPointwise_analytic D β ξ hT cut G S O r out o C W D₀ v),
      quotientTaylor_eq_iterated v (hg.add hd)]
    rfl
  exact hEval.trans (hAdd.trans (congrArg₂ (· + ·) hSum hDiag))

private theorem sumAllocatedFibres {A P D : Type*} {B C : A → Type*}
    [Fintype A] [Fintype P] [Fintype D] [∀ a, Fintype (B a)] [∀ a, Fintype (C a)]
    (w : ((Σ a, P × B a × C a) ⊕ D) → ℂ) :
    (∑ a, ∑ p, ∑ b, ∑ c, w (.inl ⟨a, p, b, c⟩)) + (∑ d, w (.inr d)) = ∑ z, w z := by
  rw [Fintype.sum_sum_type w, Fintype.sum_sigma (fun a => w (.inl a))]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type (fun p => w (.inl ⟨a, p⟩))]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type (fun z => w (.inl ⟨a, p, z⟩))]

private theorem jointFourierAtomSum (w : SourceWord) (v : QuotientWord T) :
    let weight := uvJointFourierAtomWeight D β ξ hT cut G S O r out o C F W D₀ w v
    (∑ a : UVJointPointwiseAddress F G v, ∑ hw : UVJointAdmittedWord E w,
      ∑ owner : Fin w.length → Fin (a.1.val + 1),
        ∑ b ∈ W a.1.val (uvNativeOutgoingHistory a.2.val.1.val) v,
          uvJointPrimitiveWeight D β ξ hT cut G S O r out o C F w v a hw.property owner b) +
      preparedDiagonalSiteCoefficient G D₀ w v = ∑ b : UVJointFourierAtom G F W w v, weight b := by
  intro weight
  refine Eq.trans ?_ (sumAllocatedFibres weight)
  refine congrArg₂ (· + ·) ?_ (preparedDiagonalSiteCoefficient_eq_occurrenceSum G D₀ w v)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro hw _
  apply Finset.sum_congr rfl
  intro owner _
  exact (Finset.sum_coe_sort _ _).symm

/-- At a fixed ordered word the independently evaluated UV seed gives
exactly the allocated joint-window rows, including at empty source. -/
theorem UVQuotientCutoff.jointPointwise_taylor_eq_fourierAtomSum
    (w : SourceWord) (v : QuotientWord T) :
    physicalT3QuotientTaylorChild (F.jointPointwise D β ξ hT cut G S O r out o C W D₀)
        0 (quotientSourceDirection E) w v =
      ∑ a : UVJointFourierAtom G F W w v,
        uvJointFourierAtomWeight D β ξ hT cut G S O r out o C F W D₀ w v a := by
  refine (jointPointwiseTaylor_split D β ξ hT cut G S O r out o C F W D₀ w v).trans ?_
  refine Eq.trans ?_ (jointFourierAtomSum D β ξ hT cut G S O r out o C F W D₀ w v)
  refine congrArg₂ (· + ·) ?_ rfl
  apply Finset.sum_congr rfl
  intro a _
  exact jointTaylorSummand D β ξ hT cut G S O r out o C F w v a
    (W a.1.val (uvNativeOutgoingHistory a.2.val.1.val) v)

end JointSeed

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

