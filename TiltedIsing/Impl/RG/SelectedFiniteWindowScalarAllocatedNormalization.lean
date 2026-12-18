-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarExteriorRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMixedOrders
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFibre
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Per-slot normalization in the exterior allocation reads -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem scaledSlot_fderiv_zero (f : (Fin 2 → ℂ) → ℂ)
    (hf : DifferentiableAt ℂ f 0) (a : ℂ) (i : Fin 2) :
    fderiv ℂ (fun t => f (a • t)) 0 (Pi.single i 1) =
      a * fderiv ℂ f 0 (Pi.single i 1) := by
  let L := a • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)
  have h0 : L 0 = 0 := map_zero _
  have hd : HasFDerivAt f (fderiv ℂ f 0) (L 0) := by simpa only [h0] using hf.hasFDerivAt
  have hComp : f ∘ L = fun t => f (a • t) := by
    funext t
    rw [Function.comp_apply]
    simp only [L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  have h := (hd.comp 0 L.hasFDerivAt).fderiv
  rw [hComp] at h
  simpa only [L, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    using congrArg (fun D : (Fin 2 → ℂ) →L[ℂ] ℂ => D (Pi.single i 1)) h

private theorem scaledGroupedVertex {d k : ℕ} (X : (Fin 2 → ℂ) → Alg d) (a : ℂ)
    (hX : ∀ u, AnalyticAt ℂ (fun t => (basis d).coord u (X t)) 0)
    (i l h : Fin k) :
    finiteWindowGroupedMixedVertex k (fun t => X (a • t)) i l h =
      a^(finiteWindowAllocationDegree (![l,i] : Fin 2 → Fin k) h) •
        finiteWindowGroupedMixedVertex k X i l h := by
  classical
  have hDegree : finiteWindowAllocationDegree (![l,i] : Fin 2 → Fin k) h =
      (if l = h then 1 else 0) + (if i = h then 1 else 0) := by
    unfold finiteWindowAllocationDegree
    rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two] <;> rfl
  have hSingle (u) (i : Fin 2) :=
    scaledSlot_fderiv_zero (fun t => (basis d).coord u (X t)) (hX u).differentiableAt a i
  have hMixed (u) :
      gmt20MixedDerivative (fun t => (basis d).coord u (X (a • t))) =
        a^2 * gmt20MixedDerivative (fun t => (basis d).coord u (X t)) := by
    have heq (t : Fin 2 → ℂ) : a • t = fun i => t i * a := by
      ext i
      exact mul_comm _ _
    simp_rw [heq]
    rw [mixedDerivative_scaleSlots (fun t => (basis d).coord u (X t)) (fun _ => a) (hX u),
      Fin.prod_univ_two, pow_two]
  unfold finiteWindowGroupedMixedVertex
  by_cases hil : l = i
  · subst l
    by_cases hi : i = h
    · subst h
      simp only [hDegree, ite_true, Nat.reduceAdd, Function.update_self, hMixed,
        Finset.smul_sum, smul_smul]
    · simp only [hDegree, hi, ite_false, ite_true, zero_add, pow_zero, one_smul,
        Function.update_of_ne (Ne.symm hi), smul_zero]
  · by_cases hl : l = h
    · subst h
      simp only [hDegree, hil, Ne.symm hil, ite_true, ite_false, add_zero, pow_one,
        Function.update_self, hSingle, Finset.smul_sum, smul_smul]
    · by_cases hi : i = h
      · subst h
        simp only [hDegree, hl, ite_true, ite_false, zero_add, pow_one,
          Function.update_of_ne (Ne.symm hl), Function.update_self, hSingle,
          Finset.smul_sum, smul_smul]
      · simp only [hDegree, hl, hi, hil, ite_false, zero_add, pow_zero, one_smul,
          Function.update_of_ne (Ne.symm hl), Function.update_of_ne (Ne.symm hi), smul_zero]

/-- An unscaled masked allocation read supplies the normalization
used by the scalar exterior test after each source coordinate is
rescaled. The factor is paid once for each mark at its actual vertex. -/
theorem finiteWindowScalarAllocated_hasSum_of_unscaledAllocation
    (w : Window) (j k : ℕ) (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ℤ × ℤ)
    (X : (Fin 2 → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L))
    (hX : ∀ u, AnalyticAt ℂ (fun t => (basis _).coord u (X t)) 0)
    (i l h : Fin k) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let tr (a : Fin 2) := if a = 0 then q else -q
    let alloc : Fin 2 → Fin k := ![l,i]
    HasSum (fun p : SelectedScalarInputWord => b.coord u
      (Q (finiteWindowAllocatedTransferWord w U col tr alloc h p)))
      (b.coord u (Q (finiteWindowGroupedMixedVertex k X i l h))) →
    HasSum (fun p : SelectedScalarInputWord => b.coord u
      (Q (selectedScalarAllocatedTransferWord w U col q alloc h p)))
      (b.coord u (Q (finiteWindowGroupedMixedVertex k (fun t => X ((w.L : ℂ)⁻¹ • t)) i l h))) := by
  intro c Q b tr alloc hSum
  rw [scaledGroupedVertex X _ hX, map_smul, map_smul, smul_eq_mul]
  exact (hSum.mul_left ((w.L : ℂ)⁻¹ ^ finiteWindowAllocationDegree alloc h)).congr_fun
    fun p => by
      have hWord : selectedScalarAllocatedTransferWord w U col q alloc h p =
          ((w.L : ℂ)⁻¹ ^ finiteWindowAllocationDegree alloc h) •
            finiteWindowAllocatedTransferWord w U col tr alloc h p := rfl
      rw [hWord, map_smul, map_smul, smul_eq_mul]

/-- The signed exterior fibre follows from the grouped run's unscaled
masked jets. Rescaling their amplitude coordinates gives the one
mode normalization per source used by the exterior test. -/
theorem packet8_finiteWindowScalarMode_hasSum_exterior_of_unscaledPreparedJets
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (q : ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (A : Fin 2 → Fin 3 → PilotEntry w → ℂ)
    (hV : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let s := c/2
    let z := zAt w g j
    let tr (e : PilotEntry w) := e.2.1.val - e.1.val
    let transfer (i : Fin 2) := if i = 0 then q else -q
    let X (col : Fin 2 → Fin 3) (t : Fin 2 → ℂ) :=
      gmt20NativeShellInput P c w.L z
        (logNormalized (packet9PilotAmplitudeHistory w g J
          (fun i e => t i * ((w.L : ℂ) * A i (col i) e)) j))
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    let b := basis (irDim c w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    (∀ i e, (∑ k, A i k e) = if tr e = (if i = 0 then q else -q) then 1 else 0) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) →
    (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j U o).variation Set.univ) ≠ ⊤ →
    (∀ (col : Fin 2 → Fin 3) (r : ℕ) (i l h : Fin (r+1)) u,
      HasSum (fun p : SelectedScalarInputWord => b.coord u
        (Q (finiteWindowAllocatedTransferWord w U col transfer (![l,i] : Fin 2 → Fin (r+1)) h p)))
        (b.coord u (Q (finiteWindowGroupedMixedVertex (r+1) (X col) i l h)))) →
    HasSum (fun o => (s : ℂ)^2 * ∫ᵛ x,
      Complex.exp (Complex.I * (dot (packet7C3WardPeriodicMode w.L q)
        (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
      ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U o])
      (∑ r ∈ Finset.univ.filter (fun r : Fin 2 → PilotEntry w => tr (r 1) = -q),
        ∑ e, finiteExteriorTerm w g J r j e) := by
  classical
  intro c P s z tr transfer X X₀ b Q hA hLog hMass hJets
  refine packet8_finiteWindowScalarMode_hasSum_exterior_of_preparedTransferJets
    w g j hj U q J hreg hModes A hV hA hLog hMass ?_
  intro col r i l h u
  let α (t : Fin 2 → ℂ) (i : Fin 2) (e : PilotEntry w) := t i * ((w.L : ℂ) * A i (col i) e)
  let V (t : Fin 2 → ℂ) := packet9PilotAmplitudeHistory w g J (α t) j
  have hα : AnalyticAt ℂ α 0 := AnalyticAt.pi fun i => AnalyticAt.pi fun e =>
    ((ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).mul analyticAt_const
  have hZero : α 0 = 0 := by ext i e; simp [α]
  have hV' : Packet9FiniteWindowAlgCoordsAnalytic V 0 := by
    intro v
    have hh := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj.le v
    rw [← hZero] at hh
    exact hh.comp hα
  have hVac : scalarPart (V 0) ≠ 0 := by
    dsimp only [V]
    rw [hZero]
    exact packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj.le
  let K := localQuadratic c w.L (fun _ => 0) (fun ω =>
    (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  have hX : Packet9FiniteWindowAlgCoordsAnalytic (X col) 0 := by
    have hh := packet9PilotCoordsLinearMap (rescaleEven (1 + z)⁻¹)
      (packet9PilotCoordsAdd (packet9PilotCoordsLogNormalized hV' hVac) (packet9PilotCoordsConst (-K) _))
    simpa [gmt20NativeShellInput, X, V, α, K, sub_eq_add_neg, map_sub] using hh
  have hh := finiteWindowScalarAllocated_hasSum_of_unscaledAllocation
    w j (r+1) U col q (X col) hX i l h u (hJets col r i l h u)
  have hScale (t : Fin 2 → ℂ) (i : Fin 2) (e : PilotEntry w) :
      α ((w.L : ℂ)⁻¹ • t) i e = t i * A i (col i) e := by
    have hL : (w.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.pos.ne'
    change ((w.L : ℂ)⁻¹ * t i) * ((w.L : ℂ) * A i (col i) e) = _
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hL, one_mul]
  have hEq : (fun t => X col ((w.L : ℂ)⁻¹ • t)) = fun t =>
      gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g J
        (fun i e => t i * A i (col i) e) j)) := by
    funext t
    change gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g J
      (α ((w.L : ℂ)⁻¹ • t)) j)) = _
    rw [funext fun i => funext (hScale t i)]
  rw [hEq] at hh
  exact hh

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
