-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticRowSubtraction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinarySampleReadout
import Mathlib.Tactic

/-! # Quadratic subtraction at one retained input occurrence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- A single low-jet quadratic input is exactly its on-site Taylor
polynomial plus the complete sample of its order-two remainder. A
finite output window keeps the signed sample complement. The original
input position and both derivative labels stay fixed in this identity. -/
theorem physicalT3_ordinaryQuadraticPrimitive_eq_local_add_sample
    [JetSamplingKernel] {R : ℝ} (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k) (hR : R ≤ JetSamplingKernel.plateau D k)
    (hπ : R ≤ Real.pi)
    (α : Fin 2 → Fin 4) (φ : (i : Fin 2) → JetLowFunction R (α i))
    (b : Fin 2 → JetMultiIndex) (hb : (∑ i, (b i).order) < 2)
    (x : ℂ) (z : Pt) :
    let r := 2 - ∑ i, (b i).order
    let f := (φ 1).jet (b 1)
    let localValue := ((φ 0).jet (b 0)).value x *
      (f.value x + if (∑ i, (b i).order) = 0 then
        (f.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x else 0)
    let row (m : JetMultiIndex) (y : Pt) :=
      if hm : m.order = r then
        jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
          jetTaylorSampling D k m.order z y *
          jetTranslatedJetProduct φ (jetQuadraticOutputWord b m
            (jetQuadraticTaylor_add_order_le b m hb hm)) x ![0, y]
      else 0
    (∀ m, Summable fun y => ‖row m y‖) ∧
    (∀ W : Finset Pt, jetTranslatedJetProduct φ b x ![0, z] =
      localValue + (∑ m : JetMultiIndex, ∑ y ∈ W, row m y) +
        ∑ m : JetMultiIndex, ∑' y : {y : Pt // y ∉ W}, row m y.val) := by
  intro r f localValue row
  let left := ((φ 0).jet (b 0)).value x
  let zc : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩
  have hrow (m : JetMultiIndex) (y : Pt) :
      row m y = if m.order = r then
        left * (jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
          (jetTaylorSampling D k m.order z y *
            (f.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)))) else 0 := by
    dsimp only [row]
    split_ifs
    · rw [jetTranslatedJetProduct_quadratic_output]
      unfold left f
      ring
    · rfl
  have hs (m : JetMultiIndex) : Summable (fun y => ‖row m y‖) := by
    by_cases hm : m.order = r
    · simpa only [hrow, ite_eq_left hm, norm_mul, mul_assoc] using
        ((f.taylorSampling_jet_summable_norm D k m.order hd z m x).mul_left
          (‖left‖ * (‖jetTaylorMonomial z m‖ * ‖(Nat.factorial m.order : ℂ)‖)))
    · simp only [hrow, ite_eq_right hm, norm_zero]
      exact summable_zero
  have hinput : jetTranslatedJetProduct φ b x ![0, z] = left * f.value (x + zc) := by
    simp only [jetTranslatedJetProduct, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
    change ((φ 0).jet (b 0)).value (x + 0) * _ = _
    rw [add_zero]
  have hfull : (∑ m : JetMultiIndex, ∑' y : Pt, row m y) =
      left * (f.value (x + zc) - f.value x - if (∑ i, (b i).order) = 0 then
        (f.directional zc).value x else 0) := by
    simp_rw [hrow]
    trans ∑ m : JetMultiIndex, left *
      (if m.order = r then jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
        ∑' y : Pt, jetTaylorSampling D k m.order z y *
          (f.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0)
    · apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp [tsum_mul_left, mul_assoc]
    · rw [← Finset.mul_sum]
      congr 1
      by_cases h : (∑ i, (b i).order) = 0
      · have hr : r = 2 := by simp [r, h]
        rw [hr, ite_eq_left h, f.taylorSampling_finite_jet_sum_two D k hd z x]
        exact f.sampled_taylor_second_at D k hd hR hπ x z
      · have h₁ : (∑ i, (b i).order) = 1 := by omega
        have hr : r = 1 := by simp [r, h₁]
        rw [hr, ite_eq_right h, sub_zero, f.taylorSampling_finite_jet_sum_one D k hd z x]
        exact f.sampled_taylor_first_at D k hd hR hπ x z
  refine ⟨hs, fun W => ?_⟩
  have hW (m : JetMultiIndex) : (∑ y ∈ W, row m y) +
      (∑' y : {y : Pt // y ∉ W}, row m y.val) = ∑' y : Pt, row m y :=
    (hs m).of_norm.sum_add_tsum_compl (s := W)
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp_rw [hW]
  rw [hinput, hfull]
  dsimp only [localValue, left, zc]
  ring

end TiltedIsing.Impl.RG.Packet3

