-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3QuotientChildTaylor
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation

/-! # Ordered source differentiation of the finite quotient preparation -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

section Taylor

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {x₀ : B}

private theorem quotientTaylor_eq_iterated {L : Type*} {c : B → L → ℂ} (v : L)
    (hc : AnalyticAt ℂ (fun X => c X v) x₀)
    (direction : CoefficientRgEdge → B) (w : SourceWord) :
    physicalT3QuotientTaylorChild c x₀ direction w v =
      (w.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ w.length
        (fun X => c X v) x₀ (direction ∘ w.get) := by
  have hw : w.map direction = List.ofFn (direction ∘ w.get) := by
    rw [← List.map_ofFn, List.ofFn_get]
  rw [physicalT3QuotientTaylorChild, hw, sourceDirectionalDerivative_ofFn hc]

private theorem foldTaylor_finite {L J : Type*} (s : Finset J) (c : B → J → L → ℂ)
    (a : J → L → ℂ) (v : L) (hc : ∀ i ∈ s, AnalyticAt ℂ (fun X => c X i v) x₀)
    (direction : CoefficientRgEdge → B) (w : SourceWord) :
    physicalT3QuotientTaylorChild (fun X v => ∑ i ∈ s, a i v * c X i v) x₀ direction w v =
      ∑ i ∈ s, a i v * physicalT3QuotientTaylorChild (fun X v => c X i v) x₀ direction w v := by
  have ha (i : J) (hi : i ∈ s) : AnalyticAt ℂ (fun X => a i v * c X i v) x₀ :=
    analyticAt_const.mul (hc i hi)
  rw [quotientTaylor_eq_iterated v (s.analyticAt_fun_sum ha), iteratedFDeriv_fun_sum_apply
    (fun i hi => (ha i hi).contDiffAt)]
  simp only [ContinuousMultilinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [quotientTaylor_eq_iterated v (hc i hi)]
  change _ * iteratedFDeriv ℂ _ (fun X => a i v • c X i v) x₀ _ = _
  rw [iteratedFDeriv_const_smul_apply' (hc i hi).contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

variable {T : RGTorusShape}

/-- The independently evaluated finite quotient contraction is analytic in
its source parameter whenever its ordered incoming coefficients are. -/
theorem QuotientProductionCutoff.coefficient_analyticAt (F : QuotientProductionCutoff T)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ) (K : B → QuotientWord T → ℂ)
    (hK : ∀ v, AnalyticAt ℂ (fun X => K X v) x₀) (u : Fin F.degree → JetLeg × Q[T]) :
    AnalyticAt ℂ (fun X => F.coefficient g (fun _ => K X) [] u) x₀ := by
  let c (X : B) (i : Fin (F.order + 1)) (_ : SourceWord)
      (v : Fin (F.family.words i).length → JetLeg × Q[T]) :=
    if F.matchesColor i v then K X ⟨_, v⟩ else 0
  have h (X : B) := physicalT3FiniteQuotientContraction_eq_productionSum Γ[T]
    (q := F.pairs) (n := F.degree) F.family F.even [] F.internal g (c X)
    (Prod.fst ∘ u) (Prod.snd ∘ u)
  have he (X : B) : F.coefficient g (fun _ => K X) [] u = _ := h X
  simp_rw [he]
  apply Finset.univ.analyticAt_fun_sum
  intro p _
  refine analyticAt_const.mul ?_
  apply Finset.univ.analyticAt_fun_prod
  intro i _
  unfold c
  split
  · exact hK _
  · exact analyticAt_const

/-- The source word allocated by the quotient contraction is the
derivative of the pointwise contraction at exactly the same windows.
The colour mask is imposed before taking the derivative. -/
theorem QuotientProductionCutoff.coefficient_taylor_of_analytic (F : QuotientProductionCutoff T)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ) (K : B → QuotientWord T → ℂ)
    (hK : ∀ v, AnalyticAt ℂ (fun X => K X v) x₀)
    (direction : CoefficientRgEdge → B) (w : SourceWord) (u : Fin F.degree → JetLeg × Q[T]) :
    physicalT3QuotientTaylorChild (fun X u => F.coefficient g (fun _ => K X) [] u)
        x₀ direction w u =
      F.coefficient g (physicalT3QuotientTaylorChild K x₀ direction) w u := by
  rw [quotientTaylor_eq_iterated u (F.coefficient_analyticAt g K hK u)]
  let c (i : Fin (F.order + 1)) (X : B)
      (v : Fin (F.family.words i).length → JetLeg × Q[T]) :=
    if F.matchesColor i v then K X ⟨_, v⟩ else 0
  have hc (i) (v) : AnalyticAt ℂ (fun X => c i X v) x₀ := by
    unfold c
    split
    · exact hK _
    · exact analyticAt_const
  unfold QuotientProductionCutoff.coefficient
  have h := physicalT3FiniteQuotientContraction_eq_taylor Γ[T] F.family F.internal
    g c x₀ direction hc w (Prod.fst ∘ u) (Prod.snd ∘ u)
  rw [h]
  congr 1
  funext i wi v
  by_cases hmask : F.matchesColor i v
  · simp only [physicalT3QuotientTaylorChild, c, ite_eq_left hmask]
  · rw [if_neg hmask, quotientTaylor_eq_iterated _ (hc i v)]
    simp [c, hmask]

/-- Source differentiation commutes with the receiving-site sum. Thus the
coefficient at an exact receiving word is computed from the independent
pointwise cutoff and consumes the ordered derivatives of the lower input. -/
theorem QuotientProductionCutoff.preparedCoefficient_taylor_of_analytic
    (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : B → QuotientWord T → ℂ) (hK : ∀ v, AnalyticAt ℂ (fun X => K X v) x₀)
    (direction : CoefficientRgEdge → B) (w : SourceWord) (v : QuotientWord T) :
    physicalT3QuotientTaylorChild (fun X v =>
        F.preparedCoefficient G A k z g (fun _ => K X) [] v) x₀ direction w v =
      F.preparedCoefficient G A k z g (physicalT3QuotientTaylorChild K x₀ direction) w v := by
  let c (X : B) (u : Fin F.degree → JetLeg × Q[T]) :=
    F.coefficient g (fun _ => K X) [] u
  unfold QuotientProductionCutoff.preparedCoefficient
  change physicalT3QuotientTaylorChild
    (fun X v => ∑ u ∈ F.outgoing, ∑ y ∈ F.receiving,
      F.receivingWeight G A k z u y v * c X u) x₀ direction w v = _
  have h := foldTaylor_finite F.outgoing
    (fun X u v => ∑ y ∈ F.receiving, F.receivingWeight G A k z u y v * c X u)
    (fun _ _ => 1) v (fun u _ => F.receiving.analyticAt_fun_sum (fun _ _ =>
      analyticAt_const.mul (F.coefficient_analyticAt g K hK u))) direction w
  simp only [one_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u _
  rw [foldTaylor_finite F.receiving (fun X _ _ => c X u)
    (fun y v => F.receivingWeight G A k z u y v) v
    (fun _ _ => F.coefficient_analyticAt g K hK u) direction w]
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (F.receivingWeight G A k z u y v * ·)
    (F.coefficient_taylor_of_analytic g K hK direction w u)

private theorem preparedCoefficient_analytic (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : B → QuotientWord T → ℂ) (hK : ∀ v, AnalyticAt ℂ (fun X => K X v) x₀)
    (v : QuotientWord T) :
    AnalyticAt ℂ (fun X => F.preparedCoefficient G A k z g (fun _ => K X) [] v) x₀ := by
  unfold QuotientProductionCutoff.preparedCoefficient
  apply F.outgoing.analyticAt_fun_sum
  intro u _
  apply F.receiving.analyticAt_fun_sum
  intro y _
  exact analyticAt_const.mul (F.coefficient_analyticAt g K hK u)

variable (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
variable (V : JetKernel A.shell.p) (R : ℕ → QuotientShellCutoff T)

/-- Pointwise preparation with no source allocation yet performed.
At each shell the finite quotient contraction acts on the functions
of the external source, then the physical affine preparation acts
on its receiving sites. -/
@[expose] noncomputable def preparedQuotientPointwise
    (seed : B → QuotientWord T → ℂ) (k : ℕ) (X : B) (v : QuotientWord T) : ℂ :=
  preparedQuotientCoefficient G A V R (fun _ => seed X) k [] v

private theorem preparedQuotientPointwise_analytic
    (seed : B → QuotientWord T → ℂ) (hSeed : ∀ v, AnalyticAt ℂ (fun X => seed X v) x₀)
    (k : ℕ) (v : QuotientWord T) :
    AnalyticAt ℂ (fun X => preparedQuotientPointwise G A V R seed k X v) x₀ := by
  induction k generalizing v with
  | zero => exact hSeed v
  | succ k ih =>
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V (k + 1)).1
    let g := quotientShellPairing G A V k
    let L := preparedQuotientPointwise G A V R seed k
    change AnalyticAt ℂ (fun X => (∑ F ∈ (R k).productions,
      F.preparedCoefficient G A (k + 1) z g (fun _ => L X) [] v) +
        preparedDiagonalSiteCoefficient G (preparedKineticDiagonal G A V (k + 1)) [] v) x₀
    exact ((R k).productions.analyticAt_fun_sum (fun F _ =>
      preparedCoefficient_analytic F G A (k + 1) z g L ih v)).add analyticAt_const

/-- At any finite depth, differentiate the pointwise cutoff in the original
source directions. This gives the recursive ordered quotient coefficient
at the same windows. The signed kinetic diagonal contributes exactly at
the empty source word. -/
theorem preparedQuotientCoefficient_eq_taylor_of_analytic
    (seed : B → QuotientWord T → ℂ) (hSeed : ∀ v, AnalyticAt ℂ (fun X => seed X v) x₀)
    (direction : CoefficientRgEdge → B) (k : ℕ) (w : SourceWord) (v : QuotientWord T) :
    preparedQuotientCoefficient G A V R (physicalT3QuotientTaylorChild seed x₀ direction) k w v =
      physicalT3QuotientTaylorChild (preparedQuotientPointwise G A V R seed k) x₀ direction w v := by
  induction k generalizing w v with
  | zero => rfl
  | succ k ih =>
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V (k + 1)).1
    let g := quotientShellPairing G A V k
    let L := preparedQuotientPointwise G A V R seed k
    let D := preparedDiagonalSiteCoefficient G (preparedKineticDiagonal G A V (k + 1))
    let f (X : B) (v : QuotientWord T) := ∑ F ∈ (R k).productions,
      F.preparedCoefficient G A (k + 1) z g (fun _ => L X) [] v
    have hL := preparedQuotientPointwise_analytic G A V R seed hSeed k
    have hf : AnalyticAt ℂ (fun X => f X v) x₀ :=
      (R k).productions.analyticAt_fun_sum (fun F _ =>
        preparedCoefficient_analytic F G A (k + 1) z g L hL v)
    have hConst : AnalyticAt ℂ (fun _ : B => D [] v) x₀ := analyticAt_const
    have hAdd :
        physicalT3QuotientTaylorChild (fun X v => f X v + D [] v) x₀ direction w v =
          physicalT3QuotientTaylorChild f x₀ direction w v +
            physicalT3QuotientTaylorChild (fun _ v => D [] v) x₀ direction w v := by
      rw [quotientTaylor_eq_iterated v (hf.add hConst),
        quotientTaylor_eq_iterated v hf,
        quotientTaylor_eq_iterated (c := fun (_ : B) v => D [] v) v hConst]
      have hd := iteratedFDeriv_add_apply (i := w.length) hf.contDiffAt hConst.contDiffAt
      have he := DFunLike.congr_fun hd (direction ∘ w.get)
      exact (congrArg ((w.length.factorial : ℂ)⁻¹ * ·) he).trans (mul_add _ _ _)
    have hD : physicalT3QuotientTaylorChild (fun _ v => D [] v) x₀ direction w v = D w v := by
      cases w with
      | nil => simp [physicalT3QuotientTaylorChild, sourceDirectionalDerivative]
      | cons e w =>
        rw [quotientTaylor_eq_iterated (c := fun (_ : B) v => D [] v) v hConst]
        simp [D, preparedDiagonalSiteCoefficient, iteratedFDeriv_succ_const]
    have hF := foldTaylor_finite (R k).productions
      (fun X F v => F.preparedCoefficient G A (k + 1) z g (fun _ => L X) [] v)
      (fun _ _ => 1) v (fun F _ => preparedCoefficient_analytic F G A (k + 1) z g L hL v)
      direction w
    simp only [one_mul] at hF
    change physicalT3QuotientTaylorChild f x₀ direction w v = _ at hF
    change (∑ F ∈ (R k).productions, F.preparedCoefficient G A (k + 1) z g
      (preparedQuotientCoefficient G A V R (physicalT3QuotientTaylorChild seed x₀ direction) k)
      w v) + D w v =
      physicalT3QuotientTaylorChild (fun X v => f X v + D [] v) x₀ direction w v
    rw [hAdd, hD, hF]
    congr 1
    apply Finset.sum_congr rfl
    intro F _
    simp_rw [F.preparedCoefficient_taylor_of_analytic G A (k + 1) z g L hL]
    have hChild := funext fun w => funext (ih w)
    rw [hChild]

end Taylor

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

