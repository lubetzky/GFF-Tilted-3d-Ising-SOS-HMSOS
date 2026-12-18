-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationLimits

import TiltedIsing.Impl.RG.ShortMemorySpatialMoments

/-! # Sampler moments from a singleton Wick envelope -/

public section

open Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_bilinear_moment_le_cover (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℝ), 0 ≤ t → t ≤ s → ∀ x : Fin 2 → Pt,
      1 + t * ∑ i, momentumNorm (rgIntegerDisplacement (x i)) ≤
        C * Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (fun _ : Fin 1 => 0)))) := by
  obtain ⟨C, hC, hpoly⟩ := shortMemory_polynomial_le_stretched_exp κ hκ
  refine ⟨4 * C, by positivity, ?_⟩
  intro s t ht hts x
  classical
  let y := Fin.append x (fun _ : Fin 1 => (0 : Pt))
  let S := wickSpatialSites s y
  let d := Metric.diam (S : Set (ℝ × ℝ))
  have hs : 0 ≤ s := ht.trans hts
  have hmem (i : Fin (2 + 1)) : s • rgIntegerDisplacement (y i) ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hzero : (0 : ℝ × ℝ) ∈ S := by
    have hy : y (Fin.natAdd 2 (0 : Fin 1)) = 0 := Fin.append_right x (fun _ => 0) 0
    have hz : rgIntegerDisplacement (0 : Pt) = 0 := by simp [rgIntegerDisplacement]
    simpa only [hy, hz, smul_zero] using hmem (Fin.natAdd 2 (0 : Fin 1))
  have hsqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnorm (z : ℝ × ℝ) : momentumNorm z ≤ 2 * ‖z‖ :=
    (momentumNorm_le_sqrt_two_mul_productNorm z).trans
      (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))
  have hsite (i : Fin 2) : t * momentumNorm (rgIntegerDisplacement (x i)) ≤ 2 * d := by
    have hy : y (Fin.castAdd 1 i) = x i := Fin.append_left x (fun _ => 0) i
    have h := Metric.dist_le_diam_of_mem S.finite_toSet.isBounded
      (hmem (Fin.castAdd 1 i)) hzero
    rw [dist_zero_right, hy, norm_smul, Real.norm_of_nonneg hs] at h
    change _ ≤ d at h
    have hz := (mul_le_mul_of_nonneg_right hts (norm_nonneg (rgIntegerDisplacement (x i)))).trans h
    have htz := mul_le_mul_of_nonneg_left (hnorm (rgIntegerDisplacement (x i))) ht
    linarith
  have hsum : t * ∑ i, momentumNorm (rgIntegerDisplacement (x i)) ≤ 2 * d + 2 * d := by
    rw [Finset.mul_sum, Fin.sum_univ_two]
    exact add_le_add (hsite 0) (hsite 1)
  have hd : 0 ≤ d := Metric.diam_nonneg
  have hcover := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sqrt_diam_le_wickSpatialLength S) hκ.le)
  calc
    _ ≤ 4 * (1 + d) ^ 2 := by nlinarith
    _ ≤ 4 * C * Real.exp (κ * Real.sqrt d) := by linarith only [hpoly d hd]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcover (by positivity)

/-- A finite translation-uniform envelope of the moving field supplies the
production first moment and a common first-moment majorant for the sampler
error. The scale carrying jet orders can be smaller than the spatial scale. -/
theorem item5_bilinear_sampler_moments_of_env
    (KF : Item5Cutoff → SourceWord → Raw) (K : SourceWord → Raw)
    (e : CoefficientRgEdge) (a : Fin 2 → Fin 4)
    (κ b s t : ℝ) (hκ : 0 < κ) (hb : 0 < b) (ht : 0 < t) (hts : t ≤ s)
    {cap : ENNReal} (hcap : cap < ⊤)
    (henv : Env (fun u (r : Item5RelativeSourceSlot 0) => ⨆ F : Item5Cutoff,
      r.weight κ b s t u * ‖KF F (r.atAnchor u).word (r.atAnchor u).degree
        (r.atAnchor u).legs (r.atAnchor u).positions‖ₑ) cap)
    (hconv : ∀ l x, Tendsto (fun F => KF F [e] 2 l x) Item5Cutoff.exhaustion
      (𝓝 (K [e] 2 l x))) :
    let M (p : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt)) :=
      t ^ (∑ i, (p.1 i).order) * (1 + t * ∑ i, momentumNorm (rgIntegerDisplacement (p.2 i)))
    (∑' p, ENNReal.ofReal (‖bilinear e (K [e]) a p.1 p.2‖ * M p)) < ⊤ ∧
    ∃ B : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ,
      (∑' p, ENNReal.ofReal (‖B p.1 p.2‖ * M p)) < ⊤ ∧
      ∀ F x, ‖bilinear e (KF F [e]) a (fun _ => JetMultiIndex.zero) x -
        bilinear e (K [e]) a (fun _ => JetMultiIndex.zero) x‖ ≤
          ‖B (fun _ => JetMultiIndex.zero) x‖ := by
  intro M
  let I := (Fin 2 → JetMultiIndex) × (Fin 2 → Pt)
  let u := anchor e
  let e₀ : Item5PinnedSources 0 0 := ⟨fun _ => item5SourceAt 0 e.2, item5SourceAt_anchor _ _⟩
  let l (p : I) : Fin 2 → JetLeg := fun i => (a i, p.1 i)
  let r (p : I) := Item5RelativeSourceSlot.bilinear e₀ (l p) p.2
  have hinj : Function.Injective r := by
    intro p q h
    have hpair : ((p.2, e₀), l p) = ((q.2, e₀), l q) := (Sigma.mk.inj_iff.mp h).2.eq
    exact Prod.ext (funext fun i => congrArg (fun z => (z.2 i).2) hpair)
      (congrArg (Prod.fst ∘ Prod.fst) hpair)
  have hslot (p : I) : (r p).atAnchor u = ⟨[e], 2, l p, fun i => p.2 i + u⟩ := by
    rw [Item5RelativeSourceSlot.atAnchor_eq_translate_zero, Item5RelativeSourceSlot.atAnchor_zero]
    simp only [r, e₀, l, u, Item5RelativeSourceSlot.bilinear, Item5RelativeSourceSlot.posWord,
      List.ofFn_zero, Item5RemainderSlot.translateSources, List.map_cons, List.map_nil,
      item5SourceAt_anchor, zero_add, show (item5SourceAt 0 e.2).2 = e.2 from rfl,
      item5SourceAt_reconstruct]
  obtain ⟨C, hC, hpoly⟩ := item5_bilinear_moment_le_cover κ hκ
  obtain ⟨A, hA, hsum⟩ := henv
  let R := C / (b ^ 2 / 2)
  have hR : 0 < R := by positivity
  have hfin (p : I) : A (r p) ≠ ⊤ :=
    ((ENNReal.le_tsum (r p)).trans_lt (hsum.trans_lt hcap)).ne
  have hM (p : I) : 0 < M p := by
    dsimp only [M]
    have hx : 0 ≤ ∑ i, momentumNorm (rgIntegerDisplacement (p.2 i)) :=
      Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
    positivity
  have hweight (p : I) : M p ≤ R * ((r p).weight κ b s t u).toReal := by
    rw [Item5RelativeSourceSlot.weight_eq_zeroAnchor,
      Item5RelativeSourceSlot.weight_bilinear_zero e₀ (l p) p.2 κ b s t hb ht,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    have hj : jetWordOrder (l p) = ∑ i, (p.1 i).order := rfl
    rw [hj]
    have hb₂ : b ^ 2 / 2 ≠ 0 := by positivity
    calc
      _ ≤ t ^ (∑ i, (p.1 i).order) *
          (C * Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p.2 (fun _ : Fin 1 => 0))))) :=
        mul_le_mul_of_nonneg_left (hpoly s t ht.le hts p.2) (by positivity)
      _ = _ := by
        have hRc : R * (b ^ 2 / 2) = C := div_mul_cancel₀ C hb₂
        rw [← mul_assoc R, hRc]
        ring
  let N (p : I) := R * (A (r p)).toReal
  have hN (p : I) : 0 ≤ N p := mul_nonneg hR.le ENNReal.toReal_nonneg
  have hsN : Summable N :=
    ((ENNReal.summable_toReal (hsum.trans_lt hcap).ne).comp_injective hinj).mul_left R
  have hF (F : Item5Cutoff) (p : I) : ‖bilinear e (KF F [e]) a p.1 p.2‖ * M p ≤ N p := by
    have h := (le_iSup _ F).trans (hA u (r p))
    rw [hslot] at h
    have hre := ENNReal.toReal_mono (hfin p) h
    rw [ENNReal.toReal_mul, toReal_enorm] at hre
    calc
      _ ≤ ‖bilinear e (KF F [e]) a p.1 p.2‖ * (R * ((r p).weight κ b s t u).toReal) :=
        mul_le_mul_of_nonneg_left (hweight p) (norm_nonneg _)
      _ = R * (((r p).weight κ b s t u).toReal * ‖bilinear e (KF F [e]) a p.1 p.2‖) := by ring
      _ ≤ N p := mul_le_mul_of_nonneg_left hre hR.le
  let cutoffNeBot := Item5Cutoff.exhaustion_neBot
  have hK (p : I) : ‖bilinear e (K [e]) a p.1 p.2‖ * M p ≤ N p :=
    le_of_tendsto ((hconv (l p) (fun i => p.2 i + u)).norm.mul_const (M p))
      (Eventually.of_forall fun F => hF F p)
  have hmass (f : I → ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ p, f p ≤ c * N p) :
      (∑' p, ENNReal.ofReal (f p)) < ⊤ := by
    have hcs := hsN.mul_left c
    have hcN (p : I) : 0 ≤ c * N p := mul_nonneg hc (hN p)
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum fun p => ENNReal.ofReal_le_ofReal (hf p))
    rw [← ENNReal.ofReal_tsum_of_nonneg hcN hcs]
    exact ENNReal.ofReal_lt_top
  refine ⟨hmass _ 1 zero_le_one (fun p => by rw [one_mul]; exact hK p), ?_⟩
  let B (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) : ℂ :=
    ((2 * N (m, x) / M (m, x) : ℝ) : ℂ)
  have hB (p : I) : ‖B p.1 p.2‖ * M p = 2 * N p := by
    rw [show B p.1 p.2 = ((2 * N p / M p : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) (hM p).le),
      div_mul_cancel₀ _ (hM p).ne']
  refine ⟨B, hmass _ 2 (by norm_num) (fun p => (hB p).le), ?_⟩
  intro F x
  let p : I := (fun _ => JetMultiIndex.zero, x)
  apply le_of_mul_le_mul_right _ (hM p)
  calc
    _ ≤ (‖bilinear e (KF F [e]) a p.1 p.2‖ + ‖bilinear e (K [e]) a p.1 p.2‖) * M p :=
      mul_le_mul_of_nonneg_right (norm_sub_le _ _) (hM p).le
    _ ≤ 2 * N p := by rw [add_mul, two_mul]; exact add_le_add (hF F p) (hK p)
    _ = _ := (hB p).symm

end TiltedIsing.Impl.RG.Packet3
