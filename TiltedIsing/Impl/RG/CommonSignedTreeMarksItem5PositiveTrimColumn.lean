-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceProbeTranslate

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSampling
import Mathlib.Tactic

/-! # The absolute singleton Taylor column in the joined source norm -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5SourceTrimAddress

/-- The actual output of a selected Taylor column before the exterior
average, written with its absolute source anchor. Each sample retains
the selected derivative slot. -/
def bilinearSampleOutput (u : Pt) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt)
    (i a : Fin 2) (y : Pt) :
    (Fin 2 → JetLeg) × (Fin 2 → Pt) :=
  (fun j => (l j, sourceBilinearUnit i a j), fun j => sourceBilinearSample x i y j + u)

/-- Restoring the exterior ordering of a Taylor-column output recovers
precisely the earlier zero-jet coefficient and the signed sampler
factor. The averaging factorial stays on the probe. -/
theorem bilinearProbe_sampleOutput (D : KernelChart) (k : ℕ)
    (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt)
    (i a : Fin 2) (y : Pt) (π : Equiv.Perm (Fin 2)) :
    let o := bilinearSampleOutput (anchor e) l x i a y
    bilinearProbe D k e (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y)) =
      ⟨⟨[e], 2, fun j => (l j, JetMultiIndex.zero), fun j => x j + anchor e⟩,
        (2 : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ) * @sourceBilinearRow D.sampler D.shell k x i a y⟩ := by
  intro o
  have he : (fun j => (o.1 j).2) = sourceBilinearUnit i a := rfl
  have hx : (fun j => o.2 j - anchor e) = sourceBilinearSample x i y := by
    funext j
    exact add_sub_cancel_right _ _
  simp only [bilinearProbe, he, hx, Function.comp_apply, Equiv.symm_apply_apply,
    ite_true, Nat.factorial_two, Nat.cast_ofNat]
  rfl

private theorem bilinearColumn_permute_sites (s : ℝ) (x : Fin 2 → Pt) (u : Pt)
    (π : Equiv.Perm (Fin 2)) :
    wickSpatialSites s (Fin.append (x ∘ π) (fun _ : Fin 1 => u)) =
      wickSpatialSites s (Fin.append x (fun _ : Fin 1 => u)) := by
  classical
  unfold wickSpatialSites
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    refine Fin.addCases (fun k hk => ⟨Fin.castAdd 1 (π k), ?_⟩)
      (fun k hk => ⟨Fin.natAdd 2 k, ?_⟩) j hj
    · simpa only [Fin.append_left, Function.comp_apply] using hk
    · simpa only [Fin.append_right] using hk
  · rintro ⟨j, hj⟩
    refine Fin.addCases (fun k hk => ⟨Fin.castAdd 1 (π.symm k), ?_⟩)
      (fun k hk => ⟨Fin.natAdd 2 k, ?_⟩) j hj
    · simpa only [Fin.append_left, Function.comp_apply, Equiv.apply_symm_apply] using hk
    · simpa only [Fin.append_right] using hk

private theorem bilinearColumn_joined_eq (κ s : ℝ) (hs : 0 ≤ s) (x : Fin 2 → Pt) (u : Pt) :
    Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append (fun j => x j + u) (fun _ : Fin 1 => u)))) =
      jetPositionWeight κ s (sourceBilinearAnchor x).val := by
  let f : Fin 3 → Pt := fun j => (sourceBilinearAnchor x).val j + u
  have hzero : f 0 = u := zero_add u
  have hsucc (k : Fin 2) : f k.succ = x k + u := rfl
  have hsites :
      wickSpatialSites s (Fin.append (fun j => x j + u) (fun _ : Fin 1 => u)) =
        wickSpatialSites s f := by
    classical
    unfold wickSpatialSites
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      refine Fin.addCases (fun k hk => ⟨k.succ, ?_⟩) (fun k hk => ⟨0, ?_⟩) j hj
      · simpa only [hsucc, Fin.append_left] using hk
      · simpa only [hzero, Fin.append_right] using hk
    · rintro ⟨j, hj⟩
      refine Fin.cases (fun hk => ⟨Fin.natAdd 2 (0 : Fin 1), ?_⟩)
        (fun k hk => ⟨Fin.castAdd 1 k, ?_⟩) j hj
      · simpa only [hzero, Fin.append_right] using hk
      · simpa only [hsucc, Fin.append_left] using hk
  rw [hsites, show f = (fun j => (sourceBilinearAnchor x).val j + u) from rfl,
    wickSpatialLength_sites_translate, wickSpatialLength_sites_eq_of_degree_le_four (by decide) s hs]
  rfl

/-- Each absolute sampler column has the source-to-field first moment
and the exact scale gain, with its share of the exterior average. Its joined
spatial weight contains both fields and the source, at any absolute
anchor. This estimate uses only validity of the common sampler. -/
theorem bilinearProbe_columnMass_le (D : KernelChart) :
    ∃ C cap : ℝ, 0 < C ∧ 0 < cap ∧
      ∀ (k : ℕ), D.sampler.Valid D.shell k →
      ∀ (κ s : ℝ), 0 ≤ κ → κ ≤ cap → 0 < s → infraredScale D.shell k ≤ s →
      ∀ (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt) (i a : Fin 2)
          (π : Equiv.Perm (Fin 2)),
        let t := infraredScale D.shell k
        let u := anchor e
        (∑' y : Pt,
          let o := bilinearSampleOutput u l x i a y
          let p := bilinearProbe D k e (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y))
          ENNReal.ofReal (t ^ jetWordOrder (o.1 ∘ π.symm) *
            Real.exp (κ * wickSpatialLength
              (wickSpatialSites t (Fin.append (o.2 ∘ π.symm) (fun _ : Fin 1 => u))))) * ‖p.weight‖ₑ) ≤
        ENNReal.ofReal ((C / 2) * (t / s) * (s * momentumNorm (rgIntegerDisplacement (x i))) *
          Real.exp (κ * wickSpatialLength
            (wickSpatialSites s (Fin.append (fun j => x j + u) (fun _ : Fin 1 => u))))) := by
  obtain ⟨C, cap, hC, hcap, hrow⟩ := @sourceBilinearRow_mass_le D.sampler
  refine ⟨C, cap, hC, hcap, ?_⟩
  intro k hv κ s hκ hc hs hts e l x i a π t u
  have ht : 0 ≤ t := (div_pos D.shell.dStar.property (by positivity)).le
  have hp (y : Pt) :
      let o := bilinearSampleOutput u l x i a y
      ‖(bilinearProbe D k e (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y))).weight‖ₑ =
        ENNReal.ofReal (1 / 2) * ‖@sourceBilinearRow D.sampler D.shell k x i a y‖ₑ := by
    dsimp only
    rw [bilinearProbe_sampleOutput, enorm_mul, enorm_mul]
    have hsign : ‖(Equiv.Perm.sign π : ℂ)‖ₑ = 1 := by
      rw [← ofReal_norm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hsign, mul_one, ← ofReal_norm, norm_inv, Complex.norm_ofNat]
    norm_num
  let S (y : Pt) :=
    ENNReal.ofReal (t ^ (∑ j, (sourceBilinearUnit i a j).order) *
      jetPositionWeight κ t (sourceBilinearAnchor (sourceBilinearSample x i y)).val) *
      ‖@sourceBilinearRow D.sampler D.shell k x i a y‖ₑ
  calc
    _ = ENNReal.ofReal (1 / 2) * ∑' y, S y := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      dsimp only
      rw [hp]
      rw [bilinearColumn_permute_sites]
      have hj (β : Fin 2 → JetLeg) : jetWordOrder (β ∘ π.symm) = jetWordOrder β :=
        Equiv.sum_comp π.symm (fun k => (β k).2.order)
      rw [hj]
      simp only [bilinearSampleOutput, jetWordOrder, S, bilinearColumn_joined_eq κ t ht]
      ac_rfl
    _ ≤ _ := by
      rw [bilinearColumn_joined_eq κ s hs.le _ u]
      refine (mul_le_mul_right (hrow D.shell k hv κ hκ hc s hs hts x i a) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      ring

/-- Sum both exterior addresses of a singleton sampler column. The
two ordered probes use their original signs and share one average. -/
theorem bilinearProbe_columnMass_sum_outer_le (D : KernelChart) :
    ∃ C cap : ℝ, 0 < C ∧ 0 < cap ∧
      ∀ (k : ℕ), D.sampler.Valid D.shell k →
      ∀ (κ s : ℝ), 0 ≤ κ → κ ≤ cap → 0 < s → infraredScale D.shell k ≤ s →
      ∀ (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt) (i a : Fin 2),
        let t := infraredScale D.shell k
        let u := anchor e
        (∑ π : Equiv.Perm (Fin 2), ∑' y : Pt,
          let o := bilinearSampleOutput u l x i a y
          let p := bilinearProbe D k e (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y))
          ENNReal.ofReal (t ^ jetWordOrder (o.1 ∘ π.symm) *
            Real.exp (κ * wickSpatialLength
              (wickSpatialSites t (Fin.append (o.2 ∘ π.symm) (fun _ : Fin 1 => u))))) * ‖p.weight‖ₑ) ≤
        ENNReal.ofReal (C * (t / s) * (s * momentumNorm (rgIntegerDisplacement (x i))) *
          Real.exp (κ * wickSpatialLength
            (wickSpatialSites s (Fin.append (fun j => x j + u) (fun _ : Fin 1 => u))))) := by
  obtain ⟨C, cap, hC, hcap, hcol⟩ := bilinearProbe_columnMass_le D
  refine ⟨C, cap, hC, hcap, ?_⟩
  intro k hv κ s hκ hc hs hts e l x i a t u
  refine (Finset.sum_le_sum fun π _ => hcol k hv κ s hκ hc hs hts e l x i a π).trans_eq ?_
  let M := (C / 2) * (t / s) * (s * momentumNorm (rgIntegerDisplacement (x i))) *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append (fun j => x j + u) (fun _ : Fin 1 => u))))
  change (∑ _ : Equiv.Perm (Fin 2), ENNReal.ofReal M) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_two, two_nsmul]
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (div_nonneg ht.le hs.le))
        (mul_nonneg hs.le (momentumNorm_nonneg _))) (Real.exp_nonneg _)
  rw [← ENNReal.ofReal_add hM hM]
  congr 1
  unfold M
  ring

end TiltedIsing.Impl.RG.Packet3.Item5SourceTrimAddress
