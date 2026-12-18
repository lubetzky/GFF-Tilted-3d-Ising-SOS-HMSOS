-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientBinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSitePolynomial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientTaylorBinding
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientTaylorBinding
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import Mathlib.Tactic

/-! # The pointwise UV quotient coefficient and its ordered source derivative -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

section UV

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
variable {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
variable (y : Fin 3 → ℂ) (G : CoefficientRgSampledPhysicalGrid T)
variable {E : Finset CoefficientRgEdge}
variable (inputs : Finset (TorusFirstTreesInput T J[T,E]))
variable (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
  (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
variable (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
  GeneratorSpace G.modes)

/-- A pointwise UV address retains the primitive history and the original
inverse Fourier choice for every emitted slot. Source allocation is
performed when this coefficient is differentiated. -/
@[expose] def UVQuotientPointwiseAddress (k : ℕ) :=
  Σ h : {h : PhysicalTorusOuterHistory J[T,E] (k + 1) G.modes // ∀ i, h.1 i ∈ inputs},
    Fin (physicalT3OuterEmittedDegree h.val) → Q[T]

noncomputable instance uvQuotientPointwiseAddressFintype (k : ℕ) :
    Fintype (UVQuotientPointwiseAddress G inputs k) := by
  unfold UVQuotientPointwiseAddress
  letI : Fintype {h : PhysicalTorusOuterHistory J[T,E] (k + 1) G.modes //
      ∀ i, h.1 i ∈ inputs} := by
    unfold PhysicalTorusOuterHistory
    infer_instance
  infer_instance

/-- The UV coefficient before source differentiation, keeping exactly
the histories that emit the requested ordered word. The normalization
is the raw kernel degree factorial used by the next connected order. -/
@[expose] noncomputable def uvQuotientPointwiseAtOrder (k : ℕ)
    (X : CoefficientRgFiniteSource E) (v : QuotientWord T) : ℂ :=
  if v.1 = 0 then 0 else
    ∑ a : {a : UVQuotientPointwiseAddress G inputs k // physicalT3OuterSiteWord G a.1.val a.2 = v},
      ((v.1.factorial : ℂ) * ∏ i, physicalT3AssignedSlotSiteCoefficient G
          (a.val.1.val.2.2.2.2 i) (a.val.2 i)) *
        physicalT3OuterEmissionAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X)
          C L a.val.1.val

private theorem uvEmission_analyticAt {k : ℕ}
    (h : PhysicalTorusOuterHistory J[T,E] (k + 1) G.modes) :
    AnalyticAt ℂ (fun X : CoefficientRgFiniteSource E =>
      physicalT3OuterEmissionAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X)
        C L h) 0 := by
  unfold physicalT3OuterEmissionAmplitude
  dsimp only
  unfold outerBBFProduct
  refine ((analyticAt_const.mul ?_).mul analyticAt_const).mul analyticAt_const
  exact Finset.univ.analyticAt_fun_prod (fun i _ =>
    outerSourceAmplitude_analyticAt D β ξ hT cut y E (h.1 i) 0)

/-- Each finite UV quotient coefficient is analytic in the independent
physical source variables, including at the empty word. -/
theorem uvQuotientPointwiseAtOrder_analytic (k : ℕ) (v : QuotientWord T) :
    AnalyticAt ℂ (fun X => uvQuotientPointwiseAtOrder D β ξ hT cut y G inputs C L k X v) 0 := by
  unfold uvQuotientPointwiseAtOrder
  split
  · exact analyticAt_const
  · exact Finset.univ.analyticAt_fun_sum (fun a _ =>
      analyticAt_const.mul (uvEmission_analyticAt D β ξ hT cut y G C L a.val.1.val))

/-- A source direction outside the supplied finite source set is zero. -/
@[expose] noncomputable def quotientSourceDirection (E : Finset CoefficientRgEdge)
    (e : CoefficientRgEdge) : CoefficientRgFiniteSource E :=
  if he : e ∈ E then Pi.single ⟨e, he⟩ 1 else 0

/-- The original connected UV multiplier at a finite window differentiates
to its allocated multiplier at the exact ordered site word. Centering
removes the degree-zero sector on both sides. -/
theorem uvQuotientPointwiseAtOrder_taylor (k : ℕ) (w : SourceWord) (v : QuotientWord T) :
    physicalT3QuotientTaylorChild (uvQuotientPointwiseAtOrder D β ξ hT cut y G inputs C L k)
      0 (quotientSourceDirection E) w v =
      if hw : ∀ i : Fin w.length, w.get i ∈ E then
        if v.1 = 0 then 0 else (v.1.factorial : ℂ) *
          physicalT3OuterQuotientChild D β ξ hT cut y G (fun i => ⟨w.get i, hw i⟩) inputs C L k v
      else 0 := by
  classical
  rw [quotientTaylor_eq_iterated v (uvQuotientPointwiseAtOrder_analytic D β ξ hT cut y G inputs C L k v)]
  by_cases hw : ∀ i : Fin w.length, w.get i ∈ E
  · rw [dif_pos hw]
    by_cases hv : v.1 = 0
    · simp [uvQuotientPointwiseAtOrder, hv]
    rw [if_neg hv]
    let dir := fun i : Fin w.length =>
      (Pi.single (⟨w.get i, hw i⟩ : E) 1 : CoefficientRgFiniteSource E)
    have hdir : quotientSourceDirection E ∘ w.get = dir := by
      funext i
      change (if h : w.get i ∈ E then Pi.single (⟨w.get i, h⟩ : E) 1 else 0) = dir i
      exact dif_pos (hw i)
    rw [hdir]
    let H := {h : PhysicalTorusOuterHistory J[T,E] (k + 1) G.modes // ∀ i, h.1 i ∈ inputs}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    let B := UVQuotientPointwiseAddress G inputs k
    let U := {a : B // physicalT3OuterSiteWord G a.1.val a.2 = v}
    let c (a : U) (X : CoefficientRgFiniteSource E) := physicalT3OuterEmissionAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E X) C L a.val.1.val
    let b (a : U) : ℂ := ∏ i, physicalT3AssignedSlotSiteCoefficient G
      (a.val.1.val.2.2.2.2 i) (a.val.2 i)
    have hc (a : U) : AnalyticAt ℂ (c a) 0 :=
      uvEmission_analyticAt D β ξ hT cut y G C L a.val.1.val
    have he (a : U) : (w.length.factorial : ℂ)⁻¹ *
        iteratedFDeriv ℂ w.length (c a) 0 dir =
        ∑ f : Fin w.length → Fin (k + 1),
          physicalT3OuterAllocatedAmplitude D β ξ hT cut y C (fun i => ⟨w.get i, hw i⟩)
            L a.val.1.val f :=
      physicalT3OuterEmissionAmplitude_eq_allocatedSum D β ξ hT cut y
        (fun i => ⟨w.get i, hw i⟩) C L a.val.1.val
    let d (a : U) : CoefficientRgFiniteSource E → ℂ := ((v.1.factorial : ℂ) * b a) • c a
    simp only [uvQuotientPointwiseAtOrder, if_neg hv]
    change _ * iteratedFDeriv ℂ _ (fun X => ∑ a : U, d a X) 0 dir = _
    have hd := iteratedFDeriv_fun_sum_apply (n := w.length) (u := Finset.univ) (f := d)
      (fun a _ => ((hc a).const_smul (c := (v.1.factorial : ℂ) * b a)).contDiffAt)
    refine (congrArg (fun q => (w.length.factorial : ℂ)⁻¹ * q dir) hd).trans ?_
    simp only [sum_apply, Finset.mul_sum]
    let J := {a : (Σ h : H, (Fin w.length → Fin (k + 1)) ×
      (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])) //
        physicalT3OuterSiteWord G a.1.val a.2.2 = v}
    let equiv : U × (Fin w.length → Fin (k + 1)) ≃ J := {
      toFun a := ⟨⟨a.1.val.1, a.2, a.1.val.2⟩, a.1.property⟩
      invFun a := (⟨⟨a.val.1, a.val.2.2⟩, a.property⟩, a.val.2.1)
      left_inv := by rintro ⟨⟨⟨a, x⟩, hx⟩, f⟩; rfl
      right_inv := by rintro ⟨⟨a, f, x⟩, hx⟩; rfl }
    let weight (a : J) := physicalT3OuterAllocatedAmplitude D β ξ hT cut y C
      (fun i => ⟨w.get i, hw i⟩) L a.val.1.val a.val.2.1 *
        ∏ i, physicalT3AssignedSlotSiteCoefficient G (a.val.1.val.2.2.2.2 i) (a.val.2.2 i)
    change _ = (v.1.factorial : ℂ) * ∑ a : J, weight a
    rw [← equiv.sum_comp weight, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [d]
    calc
      _ = ((v.1.factorial : ℂ) * b a) *
          ((w.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ w.length (c a) 0 dir) := by
        rw [iteratedFDeriv_const_smul_apply (hc a).contDiffAt]
        simp only [smul_apply, smul_eq_mul]
        exact mul_left_comm _ _ _
      _ = _ := by
        rw [he a, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        dsimp only [weight, equiv, Equiv.coe_fn_mk]
        change _ = _ * (_ * b a)
        ring
  · rw [dif_neg hw]
    push_neg at hw
    obtain ⟨i, hi⟩ := hw
    have hdir : (quotientSourceDirection E ∘ w.get) i = 0 := by
      change quotientSourceDirection E (w.get i) = 0
      rw [quotientSourceDirection, dif_neg hi]
    have hz := (iteratedFDeriv ℂ w.length
      (fun X => uvQuotientPointwiseAtOrder D β ξ hT cut y G inputs C L k X v) 0).map_coord_zero i hdir
    rw [hz, mul_zero]

end UV

section Cutoff

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
variable {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
variable (y : Fin 3 → ℂ) (G : CoefficientRgSampledPhysicalGrid T)
variable {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
variable (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
  (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
variable (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
  GeneratorSpace G.modes)
variable (D₀ : Fin G.modes → ℂ)

/-- The pointwise UV seed includes the prescribed residual diagonal as
an independent, source-constant term on the original Fourier modes. -/
@[expose] noncomputable def UVQuotientCutoff.pointwise (X : CoefficientRgFiniteSource E)
    (v : QuotientWord T) : ℂ :=
  (∑ k ∈ F.orders, uvQuotientPointwiseAtOrder D β ξ hT cut y G F.inputs C L k X v) +
    preparedDiagonalSiteCoefficient G D₀ [] v

/-- Both the finite connected orders and the prescribed diagonal of the
UV cutoff give analytic pointwise functions of the sources. -/
theorem UVQuotientCutoff.pointwise_analytic (v : QuotientWord T) :
    AnalyticAt ℂ (fun X => F.pointwise D β ξ hT cut y G C L D₀ X v) 0 :=
  (F.orders.analyticAt_fun_sum (fun k _ =>
    uvQuotientPointwiseAtOrder_analytic D β ξ hT cut y G F.inputs C L k v)).add analyticAt_const

/-- The finite UV source coefficients are obtained by differentiating
the pointwise cutoff. The deterministic residual stays in degree two
at the empty source word. -/
theorem UVQuotientCutoff.coefficient_eq_pointwiseTaylor (w : SourceWord) (v : QuotientWord T) :
    F.coefficient D β ξ hT cut y G C L D₀ w v =
      physicalT3QuotientTaylorChild (F.pointwise D β ξ hT cut y G C L D₀)
        0 (quotientSourceDirection E) w v := by
  classical
  let c := uvQuotientPointwiseAtOrder D β ξ hT cut y G F.inputs C L
  let f (X : CoefficientRgFiniteSource E) (v : QuotientWord T) := ∑ k ∈ F.orders, c k X v
  let diag := preparedDiagonalSiteCoefficient G D₀
  let dir := quotientSourceDirection E
  have hc (k : ℕ) (v : QuotientWord T) : AnalyticAt ℂ (fun X => c k X v) 0 :=
    uvQuotientPointwiseAtOrder_analytic D β ξ hT cut y G F.inputs C L k v
  have hf : AnalyticAt ℂ (fun X => f X v) 0 :=
    F.orders.analyticAt_fun_sum (fun k _ => hc k v)
  have hConst : AnalyticAt ℂ (fun _ : CoefficientRgFiniteSource E => diag [] v) 0 :=
    analyticAt_const
  have hAdd :
      physicalT3QuotientTaylorChild (fun X v => f X v + diag [] v) 0 dir w v =
        physicalT3QuotientTaylorChild f 0 dir w v +
          physicalT3QuotientTaylorChild (fun _ v => diag [] v) 0 dir w v := by
    rw [quotientTaylor_eq_iterated v (hf.add hConst), quotientTaylor_eq_iterated v hf,
      quotientTaylor_eq_iterated (c := fun (_ : CoefficientRgFiniteSource E) v => diag [] v) v hConst]
    have hd := iteratedFDeriv_add_apply (i := w.length) hf.contDiffAt hConst.contDiffAt
    have he := DFunLike.congr_fun hd (dir ∘ w.get)
    exact (congrArg ((w.length.factorial : ℂ)⁻¹ * ·) he).trans (mul_add _ _ _)
  have hDiag : physicalT3QuotientTaylorChild (fun _ v => diag [] v) 0 dir w v = diag w v := by
    cases w with
    | nil => simp [physicalT3QuotientTaylorChild, sourceDirectionalDerivative]
    | cons e w =>
      rw [quotientTaylor_eq_iterated (c := fun (_ : CoefficientRgFiniteSource E) v => diag [] v)
        v hConst]
      simp [diag, preparedDiagonalSiteCoefficient, iteratedFDeriv_succ_const]
  have hSum := foldTaylor_finite F.orders (fun X k v => c k X v) (fun _ _ => 1) v
    (fun k _ => hc k v) dir w
  simp only [one_mul] at hSum
  change physicalT3QuotientTaylorChild f 0 dir w v = _ at hSum
  rw [UVQuotientCutoff.coefficient]
  change _ = physicalT3QuotientTaylorChild (fun X v => f X v + diag [] v) 0 dir w v
  rw [hAdd, hDiag, hSum]
  congr 1
  have hOrder (k : ℕ) : physicalT3QuotientTaylorChild (c k) 0 dir w v =
      if hw : ∀ i : Fin w.length, w.get i ∈ E then
        if v.1 = 0 then 0 else (v.1.factorial : ℂ) *
          physicalT3OuterQuotientChild D β ξ hT cut y G (fun i => ⟨w.get i, hw i⟩) F.inputs C L k v
      else 0 :=
    uvQuotientPointwiseAtOrder_taylor D β ξ hT cut y G F.inputs C L k w v
  simp_rw [hOrder]
  by_cases hw : ∀ i : Fin w.length, w.get i ∈ E <;> simp [hw]

end Cutoff

/-- The physical coefficient consumed at a native upper child is the
ordered derivative of the pointwise finite regular recursion, seeded
by the compensated UV data on the same grid and in the same units. -/
theorem physicalPreparedQuotientCoefficient_eq_pointwiseTaylor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (w : SourceWord) (v : QuotientWord T) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let D₀ := preparedUVResidualDiagonal G S O 0
    physicalPreparedQuotientCoefficient D β ξ hT G S O cut r out F V R k w v =
      physicalT3QuotientTaylorChild
        (preparedQuotientPointwise G (movingNativeChart O) V R
          (F.pointwise D β ξ hT cut G.twist G C L D₀) k) 0 (quotientSourceDirection E) w v := by
  intro C L D₀
  have h := funext fun w => funext (F.coefficient_eq_pointwiseTaylor D β ξ hT cut G.twist G C L D₀ w)
  change preparedQuotientCoefficient G (movingNativeChart O) V R
    (F.coefficient D β ξ hT cut G.twist G C L D₀) k w v = _
  exact (congrArg (fun seed => preparedQuotientCoefficient G (movingNativeChart O) V R seed k w v) h).trans
    (preparedQuotientCoefficient_eq_taylor_of_analytic G (movingNativeChart O) V R _
      (F.pointwise_analytic D β ξ hT cut G.twist G C L D₀) (quotientSourceDirection E) k w v)

/-- At an upper address the independently differentiated cutoff reads
exactly the uncollected prepared atoms at the child's native orders. -/
theorem physicalPreparedUpperChildTaylor_eq_atomSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (w : SourceWord) (B : QuotientProductionCutoff T)
    (u : Fin B.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex B.family w (physicalT3QuotientWindow Γ[T] B.internal))
    (i : Fin (B.order + 1)) :
    let A := movingNativeChart O
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let D₀ := preparedUVResidualDiagonal G S O 0
    let wi := subword w p.1 i
    let v := B.childWord w u p i
    physicalT3QuotientTaylorChild
        (preparedQuotientPointwise G A V R (F.pointwise D β ξ hT cut G.twist G C L D₀) k)
        0 (quotientSourceDirection E) wi v =
      ∑ a : PreparedQuotientAtom G R (F.Atom G) k wi v,
        preparedQuotientAtomWeight G A V R
          (F.atomWeight D β ξ hT cut G.twist G C L D₀) k wi v a := by
  intro A C L D₀ wi v
  exact (physicalPreparedQuotientCoefficient_eq_pointwiseTaylor D β ξ hT G S O cut r out
    F V R k wi v).symm.trans
    (physicalPreparedUpperChild_eq_atomSum D β ξ hT G S O cut r out F V R k w B u p i)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

