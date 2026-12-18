-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteCutoffDecomposition
public import TiltedIsing.Impl.RG.CoefficientRgSourcePhysicalTaylorDisc
public import TiltedIsing.Impl.RG.EdgeProfileRepresentation
public import TiltedIsing.Impl.RG.SmoothSourceJointCumulants
import Mathlib.Tactic

/-! # Joint shell and tuple summability for the lattice telescope

The shell Taylor bound from the physical source producer has a geometric
factor uniform in the ordered source tuple. Together with the sampled
Schwartz profile norms, it gives one absolutely summable series over both
indices. This is the Fubini input needed to pass from the finite source
telescopes to the tested lattice telescope (§5.7.1 [`sec:sharp-source-flow`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).
-/

@[expose] public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.RG TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

private theorem packet9_summable_tuple_product {E : Type*} {m : ℕ}
    (f : Fin m → E → ℝ) (hf₀ : ∀ i x, 0 ≤ f i x)
    (hf : ∀ i, Summable (f i)) :
    Summable (fun e : Fin m → E => ∏ i, f i (e i)) := by
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
      have hTail := ih (fun i => f i.succ) (fun i => hf₀ i.succ) (fun i => hf i.succ)
      have hProd := (hf 0).mul_of_nonneg hTail (hf₀ 0)
        (fun x => Finset.prod_nonneg fun i _ => hf₀ i.succ (x i))
      let e : (Fin (m + 1) → E) ≃ E × (Fin m → E) :=
        (Fin.insertNthEquiv (fun _ : Fin (m + 1) => E) 0).symm
      refine (e.summable_iff.mpr hProd).congr fun x => ?_
      change f 0 (x 0) * (∏ i : Fin m, f i.succ (x i.succ)) = _
      rw [Fin.prod_univ_succ]

private theorem packet9_joint_shell_exchange {ι : Type*} {f : ℕ → ι → ℂ}
    {g u : ι → ℂ} (hJoint : Summable (fun p : ℕ × ι => f p.1 p.2))
    (hPoint : ∀ i, HasSum (fun j => f j i) (g i - u i))
    (hg : Summable g) (hu : Summable u) :
    HasSum (fun j => ∑' i, f j i) (∑' i, g i - ∑' i, u i) := by
  have hOuter := hJoint.hasSum.prod_fiberwise fun j => (hJoint.prod_factor j).hasSum
  have hSwap : Summable (fun p : ι × ℕ => f p.2 p.1) :=
    hJoint.prod_symm
  have hInner := hSwap.hasSum.prod_fiberwise hPoint
  have hInner' : HasSum (fun i : ι => g i - u i) (∑' p : ι × ℕ, f p.2 p.1) := hInner
  have hDifference := hg.hasSum.sub hu.hasSum
  have hValue := hInner'.unique hDifference
  have hProductSum : ∑' p : ℕ × ι, f p.1 p.2 =
      ∑' i, g i - ∑' i, u i := by
    calc
      ∑' p : ℕ × ι, f p.1 p.2 = ∑' p : ι × ℕ, f p.2 p.1 :=
        (Equiv.prodComm ℕ ι).tsum_eq (fun p : ι × ℕ => f p.2 p.1)
      _ = ∑' i, g i - ∑' i, u i := hValue
  exact hProductSum ▸ hOuter

private theorem packet9_tupleReadout_eq_finiteTaylor_of_powerSeries
    (G : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
    {E : Finset CoefficientRgEdge}
    {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ}
    {r : ENNReal}
    (hG : HasFPowerSeriesOnBall (𝕜 := ℂ) (G E) p 0 r)
    (hcompat : ∀ {F : Finset CoefficientRgEdge} (hFE : F ⊆ E)
      (A : CoefficientRgFiniteSource F),
      G F A = G E (coefficientRgSourceExtendTo F E A))
    {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTupleReadout G (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (G E) e := by
  let F := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
  have hFE : F ⊆ E := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e i).property
  let e₀ (i : Fin m) : F :=
    ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  exact coefficientRgSourceTaylorReadout_eq_of_extension
    (coefficientRgSourceExtendTo F E) Metric.isOpen_eball
    (Metric.mem_eball_self hG.r_pos)
    hG.analyticOnNhd.contDiffOn_of_completeSpace
    (Filter.Eventually.of_forall (hcompat hFE)) e₀ e
    (fun i => coefficientRgSourceExtendTo_single hFE (e₀ i))

private theorem packet9_sourceTupleReadout_perm
    (G : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
    {E : Finset CoefficientRgEdge}
    {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ}
    {r : ENNReal}
    (hG : HasFPowerSeriesOnBall (𝕜 := ℂ) (G E) p 0 r)
    (hGA : AnalyticAt ℂ (G E) 0)
    (hcompat : ∀ {F : Finset CoefficientRgEdge} (hFE : F ⊆ E)
      (A : CoefficientRgFiniteSource F),
      G F A = G E (coefficientRgSourceExtendTo F E A))
    {m : ℕ} (e : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    coefficientRgSourceTupleReadout G (Subtype.val ∘ (e ∘ σ)) =
      coefficientRgSourceTupleReadout G (Subtype.val ∘ e) := by
  rw [packet9_tupleReadout_eq_finiteTaylor_of_powerSeries G hG hcompat (e ∘ σ),
    packet9_tupleReadout_eq_finiteTaylor_of_powerSeries G hG hcompat e]
  unfold coefficientRgSourceTaylorReadout
  exact congrArg ((Nat.factorial m : ℂ)⁻¹ * ·)
    ((hGA.contDiffAt).iteratedFDeriv_comp_perm
      (fun i => Pi.single (e i) (1 : ℂ)) σ)

private theorem packet9_physicalReadout_telescope
    [LinearOrder FieldOccurrence] {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν) (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (C c r₀ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hTaylor : CoefficientRgSourceShellPhysicalTaylorOn D shells H V₀ bulkKernel C c
      (fun _ => r₀))
    (hProducer : Packet9ResponseIsProducer B
      (coefficientRgFirstStepUltravioletSource bulkKernel)
      (fun E j => sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) (F := E) j))
    {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).limit) e =
      coefficientRgSourceTupleReadout (coefficientRgFirstStepUltravioletSource bulkKernel) e +
        ∑' j, coefficientRgSourceTupleReadout
          (fun E => sourceRGSourceOnlyScaleTerm D shells H V₀
            (coefficientRgFirstStepSourceField bulkKernel D.shell.p) (F := E) j) e := by
  classical
  let U (E : Finset CoefficientRgEdge) := coefficientRgFirstStepUltravioletSource bulkKernel E
  let L (j : ℕ) (E : Finset CoefficientRgEdge) :=
    sourceRGSourceOnlyScaleTerm D shells H V₀
      (coefficientRgFirstStepSourceField bulkKernel D.shell.p) (F := E) j
  let E := coefficientRgEdgeTupleSupport e
  let eE (i : Fin m) : E := ⟨e i, mem_coefficientRgEdgeTupleSupport e i⟩
  have hTaylor' := hTaylor
  obtain ⟨_, hUpower, hLpower, hLbound, hUbound, _⟩ := hTaylor
  obtain ⟨T, hTC, hTr, hKernel, hUVKernel⟩ :=
    coefficientRgSourceTaylorControl_of_physicalTaylorOn hC hc.le hTaylor' E
  have hUcompat {F : Finset CoefficientRgEdge} (hFE : F ⊆ E)
      (A : CoefficientRgFiniteSource F) :=
    (coefficientRgSourceOnly_terms_eq_of_extension D shells H V₀ bulkKernel A
      (coefficientRgSourceExtendTo F E A)
      (coefficientRgSourceExtendTo_zeroExtension hFE A)).1
  have hLcompat {F : Finset CoefficientRgEdge} (hFE : F ⊆ E)
      (A : CoefficientRgFiniteSource F) (j : ℕ) :=
    (coefficientRgSourceOnly_terms_eq_of_extension D shells H V₀ bulkKernel A
      (coefficientRgSourceExtendTo F E A)
      (coefficientRgSourceExtendTo_zeroExtension hFE A)).2 j
  obtain ⟨pU, hpU⟩ := hUpower E
  have hUanalytic : AnalyticAt ℂ (U E) 0 := hpU.analyticOnNhd 0
    (Metric.mem_eball_self hpU.r_pos)
  have hUsymm (σ : Equiv.Perm (Fin m)) :=
    packet9_sourceTupleReadout_perm U hpU hUanalytic hUcompat eE σ
  have hLanalytic (j : ℕ) : AnalyticAt ℂ (L j E) 0 := by
    obtain ⟨p, hp⟩ := hLpower j E
    exact hp.analyticOnNhd 0 (Metric.mem_eball_self hp.r_pos)
  have hLsymm (j : ℕ) (σ : Equiv.Perm (Fin m)) :
      coefficientRgSourceTupleReadout (L j) (Subtype.val ∘ (eE ∘ σ)) =
        coefficientRgSourceTupleReadout (L j) (Subtype.val ∘ eE) := by
    obtain ⟨p, hp⟩ := hLpower j E
    exact packet9_sourceTupleReadout_perm (L j) hp (hLanalytic j)
      (fun hFE A => hLcompat hFE A j) eE σ
  have hCoeffSymm (σ : Equiv.Perm (Fin m)) :
      T.coefficient m (eE ∘ σ) = T.coefficient m eE := by
    change T.uvKernel m (eE ∘ σ) +
      ∑' j, T.kernel j m (eE ∘ σ) =
        T.uvKernel m eE +
          ∑' j, T.kernel j m eE
    rw [hUVKernel m (eE ∘ σ), hUVKernel m eE, hUsymm σ]
    have hsum : (fun j => T.kernel j m (eE ∘ σ)) = fun j => T.kernel j m eE := by
      funext j
      rw [hKernel j m (eE ∘ σ), hKernel j m eE, hLsymm j σ]
    rw [hsum]
  have hPermSum :
      (∑ σ : Equiv.Perm (Fin m), T.coefficient m (eE ∘ σ)) =
        (Nat.factorial m : ℂ) * T.coefficient m eE := by
    calc
      (∑ σ : Equiv.Perm (Fin m), T.coefficient m (eE ∘ σ)) =
          ∑ _σ : Equiv.Perm (Fin m), T.coefficient m eE :=
        Finset.sum_congr rfl fun σ _ => hCoeffSymm σ
      _ = (Nat.factorial m : ℂ) * T.coefficient m eE := by
        simp [Fintype.card_perm]
  have hDerivControl := T.iteratedFDeriv_limit_single m eE
  have hRadius : 0 < T.functional.radius := T.radius_pos
  have hNear : (fun A => (B.sourceFunctional E).limit A) =ᶠ[𝓝 0]
      (T.functional.limit) := by
    let r := min (B.sourceFunctional E).radius T.functional.radius
    have hr : 0 < r := lt_min (B.sourceFunctional E).radius_pos T.functional.radius_pos
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) hr] with A hA
    rw [Metric.mem_ball, dist_zero_right] at hA
    have hBA : ‖A‖ < (B.sourceFunctional E).radius :=
      lt_of_lt_of_le hA (min_le_left _ _)
    have hTA : ‖A‖ < T.functional.radius :=
      lt_of_lt_of_le hA (min_le_right _ _)
    have hBseries := (B.sourceFunctional E).series_eq A hBA
    rw [hProducer.1 E] at hBseries
    simp_rw [hProducer.2 E] at hBseries
    rw [T.functional.series_eq A hTA]
    simpa only [T.functional_ultraviolet, T.functional_scaleTerm, U, L] using hBseries
  have hDeriv :
      iteratedFDeriv ℂ m (B.sourceFunctional E).limit 0
          (fun i => Pi.single (eE i) (1 : ℂ)) =
        (Nat.factorial m : ℂ) * T.coefficient m eE := by
    calc
      iteratedFDeriv ℂ m (B.sourceFunctional E).limit 0
          (fun i => Pi.single (eE i) (1 : ℂ)) =
        iteratedFDeriv ℂ m T.functional.limit 0
          (fun i => Pi.single (eE i) (1 : ℂ)) :=
        congrArg (fun Q => Q (fun i => Pi.single (eE i) (1 : ℂ)))
          ((hNear.iteratedFDeriv ℂ m).eq_of_nhds)
      _ = ∑ σ : Equiv.Perm (Fin m), T.coefficient m (eE ∘ σ) := by
        exact hDerivControl
      _ = (Nat.factorial m : ℂ) * T.coefficient m eE := hPermSum
  have hReadout :
      coefficientRgSourceTupleReadout (fun F => (B.sourceFunctional F).limit) e =
        (Nat.factorial m : ℂ)⁻¹ *
          iteratedFDeriv ℂ m (B.sourceFunctional E).limit 0
            (fun i => Pi.single (eE i) (1 : ℂ)) := by
    rfl
  rw [hReadout, hDeriv]
  have hK : (fun j => T.kernel j m eE) = fun j =>
      coefficientRgSourceTupleReadout (L j) (Subtype.val ∘ eE) := by
    funext j
    exact hKernel j m eE
  have hCoeffExpand : T.coefficient m eE =
      coefficientRgSourceTupleReadout U (Subtype.val ∘ eE) +
        ∑' j, coefficientRgSourceTupleReadout (L j) (Subtype.val ∘ eE) := by
    change T.uvKernel m eE + ∑' j, T.kernel j m eE = _
    rw [hUVKernel m eE, hK]
  have hfac : (Nat.factorial m : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  calc
    (Nat.factorial m : ℂ)⁻¹ * ((Nat.factorial m : ℂ) * T.coefficient m eE) =
        T.coefficient m eE := by field_simp [hfac]
    _ = coefficientRgSourceTupleReadout U (Subtype.val ∘ eE) +
        ∑' j, coefficientRgSourceTupleReadout (L j) (Subtype.val ∘ eE) := hCoeffExpand
    _ = coefficientRgSourceTupleReadout
          (coefficientRgFirstStepUltravioletSource bulkKernel) e +
        ∑' j, coefficientRgSourceTupleReadout
          (fun E => sourceRGSourceOnlyScaleTerm D shells H V₀
            (F := E) (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j) e := by
        have heval : Subtype.val ∘ eE = e := by
          funext i
          rfl
        rw [heval]

theorem packet9LatticeTestedTelescope_of_physicalTaylorOn
    [LinearOrder FieldOccurrence] {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν) (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (C c r₀ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hTaylor : CoefficientRgSourceShellPhysicalTaylorOn D shells H V₀ bulkKernel C c
      (fun _ => r₀))
    (hProducer : Packet9ResponseIsProducer B
      (coefficientRgFirstStepUltravioletSource bulkKernel)
      (fun E j => sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) (F := E) j)) :
    Packet9LatticeTestedTelescope B := by
  classical
  have hTaylor' := hTaylor
  obtain ⟨_, hUpower, hLpower, hLbound, hUbound, _⟩ := hTaylor
  refine ⟨?_, ?_⟩
  · intro E
    constructor
    · rw [hProducer.1 E]
      obtain ⟨p, hp⟩ := hUpower E
      exact hp.analyticOnNhd 0 (Metric.mem_eball_self hp.r_pos)
    · intro j
      rw [hProducer.2 E j]
      obtain ⟨p, hp⟩ := hLpower j E
      exact hp.analyticOnNhd 0 (Metric.mem_eball_self hp.r_pos)
  · intro m hm ε R S a ha k
    let A := packet9LatticeProfiles a k
    let U := fun E => (B.sourceFunctional E).ultraviolet
    let L := fun j E => (B.sourceFunctional E).scaleTerm j
    have hA : ∀ i, Summable (fun e => ‖A i e‖) :=
      fun i => packet9_latticeProfile_summable (a i) k
    have hTuple : Summable (fun e : Fin m → CoefficientRgEdge =>
        ∏ i, ‖A i (e i)‖) :=
      packet9_summable_tuple_product (fun i e => ‖A i e‖)
        (fun _ _ => norm_nonneg _) hA
    have hGeo : Summable (fun j : ℕ => coefficientRgSourceRatio ^ j) :=
      summable_geometric_of_lt_one coefficientRgSourceRatio_pos.le
        coefficientRgSourceRatio_lt_one
    let f (j : ℕ) (e : Fin m → CoefficientRgEdge) :=
      coefficientRgSourceTupleReadout (fun E => L j E) e * ∏ i, A i (e i)
    let bound (p : ℕ × (Fin m → CoefficientRgEdge)) :=
      C ^ m * (coefficientRgSourceRatio ^ p.1 * ∏ i, ‖A i (p.2 i)‖)
    have hBoundSummable : Summable bound := by
      have hProduct : Summable (fun p : ℕ × (Fin m → CoefficientRgEdge) =>
          coefficientRgSourceRatio ^ p.1 * ∏ i, ‖A i (p.2 i)‖) := by
        apply (summable_prod_of_nonneg
          (f := fun p : ℕ × (Fin m → CoefficientRgEdge) =>
            coefficientRgSourceRatio ^ p.1 * ∏ i, ‖A i (p.2 i)‖)
          (fun p => mul_nonneg (pow_nonneg coefficientRgSourceRatio_pos.le _)
            (Finset.prod_nonneg fun i _ => norm_nonneg _))).2
        constructor
        · intro j
          simpa using hTuple.mul_left (coefficientRgSourceRatio ^ j)
        · have hsum : Summable (fun j : ℕ => coefficientRgSourceRatio ^ j *
              (∑' e : Fin m → CoefficientRgEdge, ∏ i, ‖A i (e i)‖)) :=
            hGeo.mul_right _
          simpa only [tsum_mul_left] using hsum
      simpa [bound, mul_assoc] using hProduct.mul_left (C ^ m)
    have hJointNorm : Summable (fun p : ℕ × (Fin m → CoefficientRgEdge) =>
        ‖f p.1 p.2‖) := by
      refine hBoundSummable.of_nonneg_of_le
        (fun p => norm_nonneg (f p.1 p.2)) ?_
      rintro ⟨j, e⟩
      change ‖coefficientRgSourceTupleReadout (fun E => L j E) e *
          ∏ i, A i (e i)‖ ≤
        C ^ m * (coefficientRgSourceRatio ^ j * ∏ i, ‖A i (e i)‖)
      rw [norm_mul, norm_prod]
      have hExp : Real.exp (-c * Real.sqrt
          (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e)) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have hS := Real.sqrt_nonneg
          (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e)
        nlinarith [mul_nonneg hc.le hS]
      have hrow := hLbound j m e
      rw [two_rpow_neg_three_mul_div_four] at hrow
      have hrow' : ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ ≤
          C ^ m * coefficientRgSourceRatio ^ j * Real.exp
            (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e)) := by
        simpa only [L, hProducer.2] using hrow
      have hread : ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ ≤
          C ^ m * coefficientRgSourceRatio ^ j := by
        calc
          ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ ≤
              C ^ m * coefficientRgSourceRatio ^ j *
                Real.exp (-c * Real.sqrt
                  (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e)) := hrow'
          _ ≤ C ^ m * coefficientRgSourceRatio ^ j * 1 := by
            exact mul_le_mul_of_nonneg_left hExp
              (mul_nonneg (pow_nonneg hC.le m)
                (pow_nonneg coefficientRgSourceRatio_pos.le j))
          _ = C ^ m * coefficientRgSourceRatio ^ j := by ring
      calc
        ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ *
            ∏ i, ‖A i (e i)‖ ≤
          (C ^ m * coefficientRgSourceRatio ^ j) *
            ∏ i, ‖A i (e i)‖ :=
          mul_le_mul_of_nonneg_right hread
            (Finset.prod_nonneg fun i _ => norm_nonneg _)
        _ = C ^ m * (coefficientRgSourceRatio ^ j * ∏ i, ‖A i (e i)‖) := by ring
    have hJoint : Summable (fun p : ℕ × (Fin m → CoefficientRgEdge) =>
        f p.1 p.2) := hJointNorm.of_norm
    have hUVNorm : Summable (fun e : Fin m → CoefficientRgEdge =>
        ‖coefficientRgSourceTupleReadout U e * ∏ i, A i (e i)‖) := by
      refine (hTuple.mul_left (C ^ m)).of_nonneg_of_le
        (fun e => norm_nonneg _) ?_
      intro e
      rw [norm_mul, norm_prod]
      have hExp : Real.exp (-c * Real.sqrt
          (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e)) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have hS := Real.sqrt_nonneg
          (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e)
        nlinarith [mul_nonneg hc.le hS]
      have hrow := hUbound m e
      have hrow' : ‖coefficientRgSourceTupleReadout U e‖ ≤
          C ^ m * Real.exp (-c * Real.sqrt
            (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e)) := by
        simpa only [U, hProducer.1] using hrow
      have hread : ‖coefficientRgSourceTupleReadout U e‖ ≤ C ^ m := by
        calc
          ‖coefficientRgSourceTupleReadout U e‖ ≤
              C ^ m * Real.exp (-c * Real.sqrt
                (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e)) := hrow'
          _ ≤ C ^ m * 1 := mul_le_mul_of_nonneg_left hExp (by positivity)
          _ = C ^ m := by ring
      calc
        ‖coefficientRgSourceTupleReadout U e‖ * ∏ i, ‖A i (e i)‖ ≤
          C ^ m * ∏ i, ‖A i (e i)‖ :=
            mul_le_mul_of_nonneg_right hread
              (Finset.prod_nonneg fun i _ => norm_nonneg _)
        _ = C ^ m * ∏ i, ‖A i (e i)‖ := rfl
    have hUV : Packet9TaylorPairingSummable U A := hUVNorm.of_norm
    have hL : ∀ j, Packet9TaylorPairingSummable (L j) A := by
      intro j
      change Summable (fun e : Fin m → CoefficientRgEdge => f j e)
      exact hJoint.prod_factor j
    have hCumulantNorm := smoothSource_jointEdgeCumulant_summable_norm B
      (show 2 ≤ m by omega) A hA
    let g (e : Fin m → CoefficientRgEdge) :=
      (Nat.factorial m : ℂ)⁻¹ *
        ((∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ))
    have hg : Summable g := hCumulantNorm.of_norm.mul_left ((Nat.factorial m : ℂ)⁻¹)
    let u (e : Fin m → CoefficientRgEdge) :=
      coefficientRgSourceTupleReadout U e * ∏ i, A i (e i)
    have hu : Summable u := hUVNorm.of_norm
    have hPoint (e : Fin m → CoefficientRgEdge) :
        HasSum (fun j => f j e) (g e - u e) := by
      have hRead := packet9_physicalReadout_telescope B D shells H V₀ bulkKernel C c r₀
        hC hc hTaylor' hProducer e
      have hShellNorm : Summable (fun j : ℕ =>
          ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖) := by
        refine (hGeo.mul_left (C ^ m)).of_nonneg_of_le
          (fun j => norm_nonneg _) ?_
        intro j
        have hrow := hLbound j m e
        rw [two_rpow_neg_three_mul_div_four] at hrow
        have hExp : Real.exp (-c * Real.sqrt
            (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e)) ≤ 1 := by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          have hS := Real.sqrt_nonneg
            (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e)
          nlinarith [mul_nonneg hc.le hS]
        calc
          ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ ≤
              C ^ m * coefficientRgSourceRatio ^ j * Real.exp
                (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e)) := by
              simpa only [L, hProducer.2] using hrow
          _ ≤ C ^ m * coefficientRgSourceRatio ^ j := by
              calc
                C ^ m * coefficientRgSourceRatio ^ j * Real.exp _ ≤
                    C ^ m * coefficientRgSourceRatio ^ j * 1 :=
                  mul_le_mul_of_nonneg_left hExp
                    (mul_nonneg (pow_nonneg hC.le m)
                      (pow_nonneg coefficientRgSourceRatio_pos.le j))
                _ = C ^ m * coefficientRgSourceRatio ^ j := by ring
      have hShellSum : HasSum (fun j => coefficientRgSourceTupleReadout
          (fun E => L j E) e)
          (coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).limit) e -
            coefficientRgSourceTupleReadout U e) := by
        have hLread (j : ℕ) : coefficientRgSourceTupleReadout (fun E => L j E) e =
            coefficientRgSourceTupleReadout
              (fun F => sourceRGSourceOnlyScaleTerm D shells H V₀
                (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j) e := by
          simp only [coefficientRgSourceTupleReadout, L, hProducer.2]
        have hUVread : coefficientRgSourceTupleReadout
            (coefficientRgFirstStepUltravioletSource bulkKernel) e =
              coefficientRgSourceTupleReadout U e := by
          simp only [coefficientRgSourceTupleReadout, U, hProducer.1]
        have hValue : ∑' j, coefficientRgSourceTupleReadout (fun E => L j E) e =
            coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).limit) e -
              coefficientRgSourceTupleReadout U e := by
          calc
            ∑' j, coefficientRgSourceTupleReadout (fun E => L j E) e =
                ∑' j, coefficientRgSourceTupleReadout
                  (fun F => sourceRGSourceOnlyScaleTerm D shells H V₀
                    (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j) e := by
              exact tsum_congr hLread
            _ = coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).limit) e -
                coefficientRgSourceTupleReadout U e := by
              rw [hRead]
              rw [hUVread]
              ring
        exact hValue ▸ hShellNorm.of_norm.hasSum
      have hFullReadout :
          coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).limit) e =
            (Nat.factorial m : ℂ)⁻¹ *
              (coefficientRgEdgeCumulant ν m e : ℂ) := by
        let E := coefficientRgEdgeTupleSupport e
        let eE (i : Fin m) : E := ⟨e i, mem_coefficientRgEdgeTupleSupport e i⟩
        have he (i : Fin m) : e i ∈ E := mem_coefficientRgEdgeTupleSupport e i
        have hder := B.coefficient_is_source_derivative E m
          (by omega : 1 ≤ m) e he
        have hcumulant := B.cumulant_eq m (by omega : 1 ≤ m) e
        have hreadout : coefficientRgSourceTupleReadout
            (fun F => (B.sourceFunctional F).limit) e =
              (Nat.factorial m : ℂ)⁻¹ *
                iteratedFDeriv ℂ m (B.sourceFunctional E).limit 0
                  (fun i => Pi.single (eE i) 1) := by
          rfl
        rw [hreadout, ← hder, hcumulant]
      have hPoint' := hShellSum.mul_left (∏ i, A i (e i))
      have hPoint'' : HasSum (fun j => f j e)
          (g e - u e) := by
        convert hPoint' using 1
        · funext j
          simp [f, mul_comm]
        · rw [hFullReadout]
          simp only [g, u]
          ring
      exact hPoint''
    have hExchange := packet9_joint_shell_exchange hJoint hPoint hg hu
    have hSeries := hExchange.mul_left (Nat.factorial m : ℂ)
    have hFinal :
        (Nat.factorial m : ℂ) * (∑' e, g e - ∑' e, u e) =
          (∑' e : Fin m → CoefficientRgEdge,
            (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)) -
            packet9TaylorPairing U A := by
      rw [show (∑' e, g e) = (Nat.factorial m : ℂ)⁻¹ *
          ∑' e, (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ) by
            simp only [g, tsum_mul_left]]
      rw [packet9TaylorPairing]
      simp only [u]
      have hfac : (Nat.factorial m : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero m
      field_simp [hfac]
    have hSeries' : HasSum (fun j => packet9TaylorPairing (L j) A)
        ((∑' e : Fin m → CoefficientRgEdge,
          (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)) -
          packet9TaylorPairing U A) := by
      have hterms (j : ℕ) : packet9TaylorPairing (L j) A =
          (Nat.factorial m : ℂ) * ∑' e, f j e := by rfl
      simpa only [hterms, hFinal] using hSeries
    exact ⟨hUV, hL, hSeries'⟩

end TiltedIsing.Impl.RG.Weak51

end
