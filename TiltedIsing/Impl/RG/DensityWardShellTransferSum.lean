-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardUVTransferSum

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A signed absorbed shell read preserves a finite transfer expansion with
the two single marks and the incoming joint mark at the same shell. -/
theorem wardAbsorbedWeight_mixedLog_eq_sum_singleTransfers
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (S : Finset (ℤ × ℤ)) (a b : (ℤ × ℤ) → ℂ) :
    let E := Alg (irDim (packet7InitialRadius D) L)
    ∀ (X Y : (ℤ × ℤ) → E) (H : (ℤ × ℤ) → (ℤ × ℤ) → E),
    let step := packet7C3WardAbsorbedWeight D g L j
    (step (∑ p ∈ S, a p • X p, ∑ q ∈ S, b q • Y q,
      ∑ p ∈ S, ∑ q ∈ S, (a p * b q) • H p q)).mixedLog =
        ∑ p ∈ S, ∑ q ∈ S, (a p * b q) • (step (X p, Y q, H p q)).mixedLog := by
  intro E X Y H step
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
  let z := P.scalarRatio (limitLocalValues c V)
  let C := P.shellCovariance c L j z
  let U := expTrunc (substitute (gmt20NativeShellInput P c L z (V L)))
  let prepare : E →ₗ[ℂ] E := substitute.toLinearMap.comp (rescaleEven (1 + z)⁻¹)
  let F : E →ₗ[ℂ] E := (partialWick C).comp (LinearMap.mulLeft ℂ U)
  let W := F 1
  let s := scalarPart W
  let inverse := s⁻¹ • ∑ k ∈ Finset.range (4 * irDim c L + 1), (1 - s⁻¹ • W) ^ k
  let M := (LinearMap.mulLeft ℂ inverse).comp F
  have hStep (x y h : E) : (step (x, y, h)).mixedLog =
      M (prepare h + prepare x * prepare y) - M (prepare x) * M (prepare y) := by
    have hW : W = partialWick C U := by simp [W, F]
    simp only [step, packet7C3WardAbsorbedWeight, packet7C3IntegrateMarks,
      Packet7C3MarkedWeight.mixedLog, M, F, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      prepare, AlgHom.toLinearMap_apply, inverse, s, hW, U, C, z, V, c, P]
  have productSum (u v : (ℤ × ℤ) → E) :
      (∑ p ∈ S, a p • u p) * (∑ q ∈ S, b q • v q) =
        ∑ p ∈ S, ∑ q ∈ S, (a p * b q) • (u p * v q) := by
    calc
      _ = ∑ p ∈ S, (a p • u p) * (∑ q ∈ S, b q • v q) := Finset.sum_mul ..
      _ = _ := by
        refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum ..).trans ?_
        exact Finset.sum_congr rfl fun q _ => smul_mul_smul_comm ..
  simp only [hStep, map_add, map_sum, map_smul, smul_sub, smul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [productSum (fun p => prepare (X p)) (fun q => prepare (Y q)),
    productSum (fun p => M (prepare (X p))) (fun q => M (prepare (Y q)))]
  simp only [map_sum, map_smul]

/-- The signed finite shell scalar has the double transfer sum required
for the opposite-transfer reduction once the three absorbed marks are
expanded at the receiving shell. -/
theorem wardTestedShellScalar_eq_sum_singleTransfers_of_absorbedMarks
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ) (j : ℕ)
    (S : Finset (ℤ × ℤ)) (a b : (ℤ × ℤ) → ℂ) :
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂
    let E := Alg (irDim (packet7InitialRadius D) L)
    ∀ (X Y : (ℤ × ℤ) → E) (H : (ℤ × ℤ) → (ℤ × ℤ) → E),
    (∀ p ∈ S, ∀ q ∈ S, A (Pi.single p 1) (Pi.single q 1) j = (X p, Y q, H p q)) →
    A a b j = (∑ p ∈ S, a p • X p, ∑ q ∈ S, b q • Y q,
      ∑ p ∈ S, ∑ q ∈ S, (a p * b q) • H p q) →
    packet7C3WardTestedShellScalar D g L w₁ w₂ a b j =
      ∑ p ∈ S, ∑ q ∈ S, a p * b q *
        packet7C3WardTestedShellScalar D g L w₁ w₂ (Pi.single p 1) (Pi.single q 1) j := by
  intro A E X Y H hSingle hExpanded
  have h := congrArg scalarPart (wardAbsorbedWeight_mixedLog_eq_sum_singleTransfers D g L j
    S a b X Y H)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change scalarPart (packet7C3WardAbsorbedWeight D g L j (A a b j)).mixedLog = _
  rw [hExpanded, h]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  change _ = a p * b q * scalarPart
    (packet7C3WardAbsorbedWeight D g L j (A (Pi.single p 1) (Pi.single q 1) j)).mixedLog
  rw [hSingle p hp q hq]

/-- The signed shell expansion propagates from the joint UV expansion.
Only the two single-mark expansions are required at each depth. -/
theorem wardTestedShellScalar_eq_sum_singleTransfers_of_singleMarks
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (S : Finset (ℤ × ℤ)) (a b : (ℤ × ℤ) → ℂ) :
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂
    let E := Alg (irDim (packet7InitialRadius D) L)
    ∀ (X Y : ℕ → (ℤ × ℤ) → E),
    let H j p q := (A (Pi.single p 1) (Pi.single q 1) j).2.2
    (∀ j, ∀ p ∈ S, ∀ q ∈ S,
      (A (Pi.single p 1) (Pi.single q 1) j).1 = X j p ∧
      (A (Pi.single p 1) (Pi.single q 1) j).2.1 = Y j q) →
    (∀ j, (A a b j).1 = ∑ p ∈ S, a p • X j p) →
    (∀ j, (A a b j).2.1 = ∑ q ∈ S, b q • Y j q) →
    (A a b 0).2.2 = (∑ p ∈ S, ∑ q ∈ S, (a p * b q) • H 0 p q) →
    ∀ j, packet7C3WardTestedShellScalar D g L w₁ w₂ a b j =
      ∑ p ∈ S, ∑ q ∈ S, a p * b q *
        packet7C3WardTestedShellScalar D g L w₁ w₂ (Pi.single p 1) (Pi.single q 1) j := by
  intro A E X Y H hSingle hLeft hRight hZero j
  let center : E →ₗ[ℂ] E := LinearMap.id - (Algebra.linearMap ℂ E).comp scalarPart
  have hPair (t p) (hp : p ∈ S) (q) (hq : q ∈ S) :
      A (Pi.single p 1) (Pi.single q 1) t = (X t p, Y t q, H t p q) :=
    Prod.ext (hSingle t p hp q hq).1 (Prod.ext (hSingle t p hp q hq).2 rfl)
  have hJoint (t : ℕ) :
      (A a b t).2.2 = ∑ p ∈ S, ∑ q ∈ S, (a p * b q) • H t p q := by
    induction t with
    | zero => exact hZero
    | succ t ih =>
        let step := packet7C3WardAbsorbedWeight D g L t
        have hMark : A a b t = (∑ p ∈ S, a p • X t p, ∑ q ∈ S, b q • Y t q,
            ∑ p ∈ S, ∑ q ∈ S, (a p * b q) • H t p q) :=
          Prod.ext (hLeft t) (Prod.ext (hRight t) ih)
        have hCenter := congrArg center
          (wardAbsorbedWeight_mixedLog_eq_sum_singleTransfers D g L t S a b (X t) (Y t) (H t))
        simp only [map_sum, map_smul] at hCenter
        change center (step (A a b t)).mixedLog = _
        rw [hMark, hCenter]
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
        change _ = (a p * b q) • center (step (A (Pi.single p 1) (Pi.single q 1) t)).mixedLog
        rw [hPair t p hp q hq]
  exact wardTestedShellScalar_eq_sum_singleTransfers_of_absorbedMarks D g L w₁ w₂ j S a b
    (X j) (Y j) (H j) (hPair j) (Prod.ext (hLeft j) (Prod.ext (hRight j) (hJoint j)))

end TiltedIsing.Impl.Reference.Packet7R1
