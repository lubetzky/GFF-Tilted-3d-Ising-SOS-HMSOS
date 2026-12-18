-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexJets
public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexHistoryParity
public import TiltedIsing.Impl.RG.FiniteWindowCommutativeExpJets
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! # Same-history two-slot jet proof

This module connects the analytic amplitude history and the central exterior algebra to the
two-slot chain rule (§5.7.1 [`sec:sharp-source-flow`]).
-/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

private theorem jetCoordLinearApply {m n : ℕ} (L : Alg m →ₗ[ℂ] Alg n)
    (U : Finset (Fin (4 * n))) (x : Alg m) :
    (basis n).coord U (L x) =
      ∑ S : Finset (Fin (4 * m)),
        (basis m).coord S x * (basis n).coord U (L (basis m S)) := by
  classical
  conv_lhs => rw [← (basis m).sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]

private theorem jetCoordMulApply {n : ℕ} (U : Finset (Fin (4 * n))) (x y : Alg n) :
    (basis n).coord U (x * y) =
      ∑ S : Finset (Fin (4 * n)), ∑ T : Finset (Fin (4 * n)),
        (basis n).coord S x * (basis n).coord T y *
          (basis n).coord U (basis n S * basis n T) := by
  classical
  conv_lhs => rw [← (basis n).sum_repr x, ← (basis n).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]
  rw [Finset.sum_comm]

private theorem jetCoordsConst {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (a : Alg n) (z : X) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun _ : X => a) z := by
  intro S
  exact analyticAt_const

private theorem jetCoordsLinearMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m n : ℕ} (L : Alg m →ₗ[ℂ] Alg n) {f : X → Alg m} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => L (f x)) z := by
  intro U
  have heq : (fun x => (basis n).coord U (L (f x))) =
      ∑ S : Finset (Fin (4 * m)),
        fun x => (basis m).coord S (f x) * (basis n).coord U (L (basis m S)) := by
    funext x
    simpa only [Finset.sum_apply] using jetCoordLinearApply L U (f x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  exact (hf S).mul analyticAt_const

private theorem jetCoordsAdd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f h : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (hh : Packet9FiniteWindowAlgCoordsAnalytic h z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x + h x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (f x + h x)) z
  simp only [map_add]
  exact (hf S).add (hh S)

private theorem jetCoordsSmul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {a : X → ℂ} {f : X → Alg n} {z : X}
    (ha : AnalyticAt ℂ a z) (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => a x • f x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (a x • f x)) z
  simp only [map_smul, smul_eq_mul]
  exact ha.mul (hf S)

private theorem jetCoordsMul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f h : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (hh : Packet9FiniteWindowAlgCoordsAnalytic h z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x * h x) z := by
  intro U
  have heq : (fun x => (basis n).coord U (f x * h x)) =
      ∑ S : Finset (Fin (4 * n)), ∑ T : Finset (Fin (4 * n)),
        fun x => (basis n).coord S (f x) * (basis n).coord T (h x) *
          (basis n).coord U (basis n S * basis n T) := by
    funext x
    simpa only [Finset.sum_apply] using jetCoordMulApply U (f x) (h x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  apply Finset.univ.analyticAt_sum
  intro T hT
  exact ((hf S).mul (hh T)).mul analyticAt_const

private theorem jetCoordsPow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) (k : ℕ) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x ^ k) z := by
  induction k with
  | zero => simpa only [pow_zero] using jetCoordsConst (1 : Alg n) z
  | succ k ih => simpa only [pow_succ] using jetCoordsMul ih hf

private theorem jetCoordsExpTrunc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => expTrunc (f x)) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (expTrunc (f x))) z
  simp only [expTrunc, map_sum, map_smul, smul_eq_mul]
  have hsum : AnalyticAt ℂ
      (∑ k ∈ Finset.range (4 * n + 2),
        fun x => ((k.factorial : ℂ)⁻¹) * (basis n).coord S (f x ^ k)) z := by
    apply (Finset.range (4 * n + 2)).analyticAt_sum
    intro k hk
    exact analyticAt_const.mul (jetCoordsPow hf k S)
  convert hsum using 1
  ext x
  simp

private theorem jetCoordsLogNormalized {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (h0 : scalarPart (f z) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => logNormalized (f x)) z := by
  have hscalar : AnalyticAt ℂ (fun x => scalarPart (f x)) z := by
    change AnalyticAt ℂ (fun x => (basis n).coord ∅ (f x)) z
    exact hf ∅
  have hinv : AnalyticAt ℂ (fun x => (scalarPart (f x))⁻¹) z := hscalar.inv h0
  have hbase := jetCoordsAdd (jetCoordsSmul hinv hf) (jetCoordsConst (-1) z)
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S
    (∑ k ∈ Finset.range (4 * n + 2),
      ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) •
        (((scalarPart (f x))⁻¹ • f x - 1) ^ (k + 1)))) z
  simp only [map_sum, map_smul, smul_eq_mul]
  have hsum : AnalyticAt ℂ
      (∑ k ∈ Finset.range (4 * n + 2),
        fun x => ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
          (basis n).coord S (((scalarPart (f x))⁻¹ • f x - 1) ^ (k + 1))) z := by
    apply (Finset.range (4 * n + 2)).analyticAt_sum
    intro k hk
    exact analyticAt_const.mul (jetCoordsPow hbase (k + 1) S)
  convert hsum using 1
  ext x
  simp

private theorem entryHistory_zero_eq_amplitude (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (t : Fin 2 → ℂ) (j : ℕ) :
    packet9PilotAmplitudeHistory w g J (fun i e => if e = r i then t i else 0) j =
      entryHistory w g J r t j := by
  exact packet9PilotAmplitudeHistory_onehot_eq_entryHistory w g J r t j

/-- Coordinatewise analytic regularity of the sourced two-slot history follows on the same
nonzero-vacuum neighborhood as the scalar history. -/
theorem packet9EntryHistory_algCoordsAnalytic_of_regular (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hj : j ≤ jointStop w) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun t : Fin 2 → ℂ =>
      entryHistory w g J r t j) 0 := by
  classical
  induction j with
  | zero =>
      intro S
      have hbase := packet9PilotUVModeWeight_algCoordsAnalytic w g J (fun e => e)
      let L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → PilotEntry w → ℂ) :=
        { toLinearMap :=
            { toFun := fun t i e => if e = r i then t i else 0
              map_add' := by intro x y; ext i e; by_cases h : e = r i <;> simp [h]
              map_smul' := by intro c t; ext i e; by_cases h : e = r i <;>
                simp [h, smul_eq_mul] }
          cont := by
            apply continuous_pi
            intro i
            apply continuous_pi
            intro e
            by_cases h : e = r i
            · simpa [h] using (continuous_apply i : Continuous fun t : Fin 2 → ℂ => t i)
            · simpa [h] using (continuous_const : Continuous fun _ : Fin 2 → ℂ => (0 : ℂ)) }
      have hcomp : Packet9FiniteWindowAlgCoordsAnalytic
          (fun t : Fin 2 → ℂ => packet9PilotUVModeWeight w g J (fun e => e) (L t)) 0 := by
        intro S
        exact (hbase S).comp_of_eq (L.analyticAt 0) (by simp)
      -- The amplitude's zero-mode variables select exactly the labelled history.
      have hcomp' : Packet9FiniteWindowAlgCoordsAnalytic
          (fun t : Fin 2 → ℂ =>
            packet9PilotAmplitudeHistory w g J (fun i e => if e = r i then t i else 0) 0) 0 := by
        intro S
        exact (hcomp S).congr (Filter.Eventually.of_forall fun t => by
          change (basis (irDim (packet7InitialRadius w.D) w.L)).coord S
              (packet9PilotUVModeWeight w g J (fun e => e) (L t)) =
            (basis (irDim (packet7InitialRadius w.D) w.L)).coord S
              (packet9PilotUVModeWeight w g J (fun e => e)
                (fun i e => if e = r i then t i else 0))
          congr 2
          )
      exact (hcomp' S).congr (Filter.Eventually.of_forall fun t => by
        exact congrArg (fun V : Alg (irDim (packet7InitialRadius w.D) w.L) =>
          (basis (irDim (packet7InitialRadius w.D) w.L)).coord S V)
          (packet9PilotAmplitudeHistory_onehot_eq_entryHistory w g J r t 0))
  | succ k ih =>
      have hprev := ih (by omega)
      have hvac : scalarPart (entryHistory w g J r (0 : Fin 2 → ℂ) k) ≠ 0 := by
        have hzero : entryHistory w g J r (0 : Fin 2 → ℂ) k =
            W w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) k 0 := by
          have hentry := packet9PilotAmplitudeHistory_onehot_eq_entryHistory w g J r
            (fun _ => 0) k
          have hz : (fun i : Fin 2 => fun e : PilotEntry w =>
              if e = r i then (0 : ℂ) else 0) =
                (fun _ : Fin 2 => (0 : PilotEntry w → ℂ)) := by
            funext i e
            simp
          rw [hz] at hentry
          have hall := packet9PilotAmplitudeHistory_allModes_eq_W w g J k
            (fun _ : Fin 2 => 0)
          have hzero' : (fun _ : Fin 2 => (0 : ℂ)) = (0 : Fin 2 → ℂ) := by
            funext i
            simp
          calc
            entryHistory w g J r (0 : Fin 2 → ℂ) k =
                packet9PilotAmplitudeHistory w g J
                  (fun _ : Fin 2 => (0 : PilotEntry w → ℂ)) k := hentry.symm
            _ = packet9PilotAmplitudeHistory w g J (fun i _ => (0 : ℂ)) k := rfl
            _ = W w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) k 0 := by
              simpa [hzero'] using hall
        rw [hzero]
        exact hreg.2.2.2.2.1 k (by omega)
      have hlog := jetCoordsLogNormalized hprev hvac
      let P := packet7C3Parameters w.D
      let c := packet7InitialRadius w.D
      let K : Alg (irDim c w.L) := localQuadratic c w.L (fun _ => 0) (fun χ =>
        (zAt w g k * Complex.I * P.sqrtDisc,
          -zAt w g k * ((χ : ℤ) : ℂ) * P.sqrtDisc))
      have hK : Packet9FiniteWindowAlgCoordsAnalytic
          (fun _ : Fin 2 → ℂ => -K) 0 := jetCoordsConst (-K) (0 : Fin 2 → ℂ)
      have hinput := jetCoordsLinearMap (rescaleEven (1 + zAt w g k)⁻¹)
        (jetCoordsAdd hlog hK)
      have hexp := jetCoordsExpTrunc (jetCoordsLinearMap substitute.toLinearMap hinput)
      have hwick := jetCoordsLinearMap (partialWick
        (P.shellCovariance c w.L k (zAt w g k))) hexp
      change Packet9FiniteWindowAlgCoordsAnalytic
        (fun t : Fin 2 → ℂ =>
          partialWick (P.shellCovariance c w.L k (zAt w g k))
            (expTrunc (substitute.toLinearMap
              (gmt20NativeShellInput P c w.L (zAt w g k)
                (logNormalized (entryHistory w g J r t k)))))) 0
      have hU : (fun t : Fin 2 → ℂ =>
          gmt20NativeShellInput P c w.L (zAt w g k)
            (logNormalized (entryHistory w g J r t k))) =
          (fun t : Fin 2 → ℂ => rescaleEven (1 + zAt w g k)⁻¹
            (logNormalized (entryHistory w g J r t k) + -K)) := by
        funext t
        simp only [gmt20NativeShellInput, K, sub_eq_add_neg]
      intro S
      exact (hwick S).congr (Filter.Eventually.of_forall fun t => by
        have hmap :
            partialWick (P.shellCovariance c w.L k (zAt w g k))
                (expTrunc (substitute.toLinearMap
                  (gmt20NativeShellInput P c w.L (zAt w g k)
                    (logNormalized (entryHistory w g J r t k))))) =
              partialWick (P.shellCovariance c w.L k (zAt w g k))
                (expTrunc (substitute.toLinearMap
                  (rescaleEven (1 + zAt w g k)⁻¹
                    (logNormalized (entryHistory w g J r t k) + -K)))) := by
          rw [congrFun hU t]
        exact (congrArg (fun V : Alg (irDim c w.L) =>
          (basis (irDim c w.L)).coord S V) hmap).symm)

/-- The current input to a sourced shell is analytic on the same regularity domain as its
incoming history. The fixed kinetic subtraction and field rescaling preserve coordinatewise
analyticity. -/
theorem packet9EntryHistoryShellInput_algCoordsAnalytic_of_regular (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hj : j ≤ jointStop w) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun t : Fin 2 → ℂ => gmt20NativeShellInput (packet7C3Parameters w.D)
        (packet7InitialRadius w.D) w.L (zAt w g j)
        (logNormalized (entryHistory w g J r t j))) 0 := by
  classical
  have hprev := packet9EntryHistory_algCoordsAnalytic_of_regular w g J r j hreg hj
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  have hA0 : entryHistory w g J r (0 : Fin 2 → ℂ) j = W w g F j 0 := by
    have hentry := packet9PilotAmplitudeHistory_onehot_eq_entryHistory w g J r
      (fun _ => 0) j
    have hzero : (fun i : Fin 2 => fun e : PilotEntry w =>
        if e = r i then (0 : ℂ) else 0) = (fun _ _ => (0 : ℂ)) := by
      funext i e
      simp
    rw [hzero] at hentry
    have hall := packet9PilotAmplitudeHistory_allModes_eq_W w g J j
      (fun _ : Fin 2 => (0 : ℂ))
    have hzero' : (fun _ : Fin 2 => (0 : ℂ)) = (0 : Fin 2 → ℂ) := by
      funext i
      simp
    calc
      entryHistory w g J r (0 : Fin 2 → ℂ) j =
          packet9PilotAmplitudeHistory w g J (fun _ _ => (0 : ℂ)) j := hentry.symm
      _ = packet9PilotAmplitudeHistory w g J (fun i e => (0 : ℂ)) j := rfl
      _ = W w g F j 0 := by simpa [hzero'] using hall
  have hvac : scalarPart (entryHistory w g J r (0 : Fin 2 → ℂ) j) ≠ 0 := by
    rw [hA0]
    exact hreg.2.2.2.2.1 j hj
  have hlog := jetCoordsLogNormalized hprev hvac
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let K : Alg (irDim c w.L) := localQuadratic c w.L (fun _ => 0) (fun χ =>
    (zAt w g j * Complex.I * P.sqrtDisc,
      -zAt w g j * ((χ : ℤ) : ℂ) * P.sqrtDisc))
  have hK : Packet9FiniteWindowAlgCoordsAnalytic
      (fun _ : Fin 2 → ℂ => -K) 0 := jetCoordsConst (-K) 0
  have hinput := jetCoordsLinearMap (rescaleEven (1 + zAt w g j)⁻¹)
    (jetCoordsAdd hlog hK)
  intro S
  simpa [gmt20NativeShellInput, P, c, K, sub_eq_add_neg] using hinput S

/-- The vacuum-normalized logarithm of a selected history remains analytic on its finite
regularity domain. -/
theorem packet9EntryHistoryLogNormalized_algCoordsAnalytic_of_regular (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hj : j ≤ jointStop w) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun t : Fin 2 → ℂ => logNormalized (entryHistory w g J r t j)) 0 := by
  classical
  have hprev := packet9EntryHistory_algCoordsAnalytic_of_regular w g J r j hreg hj
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  have hA0 : entryHistory w g J r (0 : Fin 2 → ℂ) j = W w g F j 0 := by
    have hentry := packet9PilotAmplitudeHistory_onehot_eq_entryHistory w g J r
      (fun _ => 0) j
    have hzero : (fun i : Fin 2 => fun e : PilotEntry w =>
        if e = r i then (0 : ℂ) else 0) = (fun i e => (0 : ℂ)) := by
      funext i e
      simp
    rw [hzero] at hentry
    have hall := packet9PilotAmplitudeHistory_allModes_eq_W w g J j
      (fun _ : Fin 2 => (0 : ℂ))
    have hzero' : (fun _ : Fin 2 => (0 : ℂ)) = (0 : Fin 2 → ℂ) := by
      funext i
      simp
    calc
      entryHistory w g J r (0 : Fin 2 → ℂ) j =
          packet9PilotAmplitudeHistory w g J (fun i e => (0 : ℂ)) j := hentry.symm
      _ = packet9PilotAmplitudeHistory w g J (fun i _ => (0 : ℂ)) j := rfl
      _ = W w g F j 0 := by simpa [hzero'] using hall
  have hvac : scalarPart (entryHistory w g J r (0 : Fin 2 → ℂ) j) ≠ 0 := by
    rw [hA0]
    exact hreg.2.2.2.2.1 j hj
  exact jetCoordsLogNormalized hprev hvac

/-- Gaussian integration is a coordinatewise analytic operation on a finite Grassmann algebra. -/
theorem packet9FiniteWindowIntegrate_algCoordsAnalytic {n : ℕ} (C : Fin n → ℂ)
    (U : (Fin 2 → ℂ) → Alg n)
    (hU : Packet9FiniteWindowAlgCoordsAnalytic U 0) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun t => integrate C (U t)) 0 := by
  have hsub := jetCoordsLinearMap substitute.toLinearMap hU
  have hexp := jetCoordsExpTrunc hsub
  have hwick := jetCoordsLinearMap (partialWick C) hexp
  simpa [integrate] using hwick

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
