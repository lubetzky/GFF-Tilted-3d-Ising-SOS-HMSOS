-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopRegression
public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowPairLimit
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowWordTransport
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowFinite
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowConfinement
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Period regression of the two generated first-shell plane readouts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical Filter Topology

private theorem planeTopClippedProbeOrder_eq_box_words {ι : Type*} {m N : ℕ} {d : ℝ}
    (a : ℝ) (probe : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (s : ℕ)
    (S : Finset ι) (hroot : ∀ x, (probe x 0).1 = 0)
    (hS : ∀ x, (∀ i, (probe x i).1 ∈ topReadoutBox N) → x ∈ S) (hd : d ≤ N) :
    planeTopClippedProbeOrder a probe weight s d =
      ∑ x ∈ S, weight x * ((s + 1).factorial : ℂ)⁻¹ *
        ∑' D : PlaneWickDatum (s + 1) m, if planeTopInputDiameter D (probe x) < d
        then planeWickTerm (planeCovariance 0 0) (planeBare a) (probe x) D else 0 := by
  rw [planeTopClippedProbeOrder_eq_box_sum a probe weight s S hroot hS hd]
  apply Finset.sum_congr rfl
  intro x _
  rw [planeTopClippedWord_eq_sum_box a (probe x) 0 (hroot x) hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  by_cases h : planeTopInputDiameter B.toWick (probe x) < d
  · simp only [ite_eq_left h, planeTopWeightedWickDatum, planeRatio_bare, planePrepared_bare]
  · simp only [ite_eq_right h, mul_zero]

private theorem planeEll_bare_eq_box {N : ℕ} (hN : 0 < N) {v : ℝ} (hv : v < 32) :
    (∑ x₂ ∈ topReadoutBox N, ∑ x₃ ∈ topReadoutBox N, ∑ x₄ ∈ topReadoutBox N,
      ∑ σ : Equiv.Perm (Fin 4),
        planeTopQuarticWeight ((x₂, x₃, x₄), σ) *
          planeBare (plaquetteParameter v) 1 (planeTopQuarticProbe ((x₂, x₃, x₄), σ))) = v := by
  let S := topReadoutBox N ×ˢ (topReadoutBox N ×ˢ topReadoutBox N)
  let a := plaquetteParameter v
  have hf (x : Position × Position × Position) (hx : x ∉ S) : planeQuarticTerm (planeBare a) x = 0 := by
    unfold planeQuarticTerm
    apply Finset.sum_eq_zero
    intro σ _
    dsimp only
    have hz : planeBare a 1 (localizedQuarticWord x.1 x.2.1 x.2.2 σ) = 0 := by
      by_contra hn
      have hk : planeBareQuarticKernel v (localizedQuarticWord x.1 x.2.1 x.2.2 σ) ≠ 0 := by
        simpa only [a, planeBare, bareCoordinate_plaquetteParameter hv] using hn
      have h := planeBareQuarticKernel_word_mem_box_of_root_zero hN v _ rfl hk
      exact hx (Finset.mem_product.mpr ⟨h 1, Finset.mem_product.mpr ⟨h 2, h 3⟩⟩)
    rw [hz, mul_zero, zero_mul]
  have hbox : (∑' x, planeQuarticTerm (planeBare a) x) =
      ∑ x ∈ S, planeQuarticTerm (planeBare a) x := tsum_eq_sum hf
  have hE : (∑ x ∈ S, planeQuarticTerm (planeBare a) x) = (v : ℂ) := by
    rw [← hbox, ← planeEll, planeEll_bare]
    exact congrArg Complex.ofReal (bareCoordinate_plaquetteParameter hv)
  dsimp only [S] at hE
  simp_rw [Finset.sum_product] at hE
  convert hE using 1
  refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ =>
    Finset.sum_congr rfl fun x₄ _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [planeTopQuarticWeight, planeTopQuarticProbe]
  ring

private theorem topBoxPlaneClippedPair_quartic_eq_plane {N : ℕ} {d : ℝ} (hd : d ≤ N) (hd₂ : 2 < d)
    (v : ℝ) (hv : v < 32) (s : ℕ) :
    (topBoxPlaneClippedPair N v s d).1 =
      (if s = 0 then (v : ℂ) else 0) + planeTopClippedProbeOrder (m := 1) (plaquetteParameter v)
        planeTopQuarticProbe planeTopQuarticWeight s d := by
  let S := (topReadoutBox N ×ˢ (topReadoutBox N ×ˢ topReadoutBox N)) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin 4)))
  let a := plaquetteParameter v
  have hN : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  have hQ := planeTopClippedProbeOrder_eq_box_words (m := 1) (N := N)
    a planeTopQuarticProbe planeTopQuarticWeight s S
    (fun _ => rfl) (fun x h =>
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h 1, Finset.mem_product.mpr ⟨h 2, h 3⟩⟩,
        Finset.mem_univ x.2⟩) hd
  change (∑ x₂ ∈ topReadoutBox N, ∑ x₃ ∈ topReadoutBox N, ∑ x₄ ∈ topReadoutBox N,
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      topBoxPlaneClippedWord (m := 2) N v d s (localizedQuarticWord x₂ x₃ x₄ σ)) = _
  rw [hQ]
  simp_rw [S, Finset.sum_product]
  have hword (x₂ x₃ x₄ : Position) (σ : Equiv.Perm (Fin 4)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        topBoxPlaneClippedWord (m := 2) N v d s (localizedQuarticWord x₂ x₃ x₄ σ) =
      let i : PlaneTopQuarticProbe := ((x₂, x₃, x₄), σ)
      let w := planeTopQuarticProbe i
      planeTopQuarticWeight i * ((s + 1).factorial : ℂ)⁻¹ *
        (∑' D : PlaneWickDatum (s + 1) 1, if planeTopInputDiameter D w < d
          then planeWickTerm (planeCovariance 0 0) (planeBare a) w D else 0) +
        planeTopQuarticWeight i * (if s = 0 then planeBare a 1 w else 0) := by
    rw [topBoxPlaneClippedWord_eq_plane (m := 1) (by decide) v hv hd hd₂ _ rfl]
    dsimp only [planeTopQuarticWeight, planeTopQuarticProbe, a]
    ring
  simp_rw [hword, Finset.sum_add_distrib]
  have hb : (∑ x₂ ∈ topReadoutBox N, ∑ x₃ ∈ topReadoutBox N, ∑ x₄ ∈ topReadoutBox N,
      ∑ σ : Equiv.Perm (Fin 4), planeTopQuarticWeight ((x₂, x₃, x₄), σ) *
        (if s = 0 then planeBare a 1 (planeTopQuarticProbe ((x₂, x₃, x₄), σ)) else 0)) =
      (if s = 0 then (v : ℂ) else 0) := by
    by_cases hs : s = 0
    · simpa only [ite_eq_left hs, a] using planeEll_bare_eq_box hN hv
    · simp [hs]
  rw [hb, add_comm]

private theorem topBoxPlaneClippedPair_kinetic_eq_plane {N : ℕ} {d : ℝ} (hd : d ≤ N) (hd₂ : 2 < d)
    (v : ℝ) (hv : v < 32) (s : ℕ) :
    (topBoxPlaneClippedPair N v s d).2 =
      planeTopClippedProbeOrder (m := 0) (plaquetteParameter v) planeTopKineticProbe planeTopKineticWeight s d := by
  let a := plaquetteParameter v
  have hK := planeTopClippedProbeOrder_eq_box_words (m := 0) (N := N)
    a planeTopKineticProbe planeTopKineticWeight s
    (topReadoutBox N) (fun _ => rfl) (fun r h => by
      have hr : -r ∈ topReadoutBox N := h 1
      simpa only [mem_topReadoutBox, Prod.fst_neg, Prod.snd_neg, abs_neg] using hr) hd
  change (∑ r ∈ topReadoutBox N, (r.1 : ℂ) *
    topBoxPlaneClippedWord (m := 1) N v d s (planeTopKineticProbe r)) =
    planeTopClippedProbeOrder (m := 0) a planeTopKineticProbe planeTopKineticWeight s d
  rw [hK]
  apply Finset.sum_congr rfl
  intro r _
  rw [topBoxPlaneClippedWord_eq_plane (m := 0) (by decide) v hv hd hd₂ _ rfl]
  have hphase (x : Position) : fermiPhase 0 x = 1 := by
    simp [fermiPhase, fermiPoint, positionCharacter]
  have hp (j : Fin 2) :
      fermiPhase (planeTopKineticProbe r j).2 (planeTopKineticProbe r j).1 = 1 := by
    fin_cases j <;> exact hphase _
  simp [a, hp, planeTopKineticWeight, hphase, planeBare, mul_assoc]

/-- The signed pair of fixed-box period limits is the bare carry
plus the clipped Wick contribution appearing in the plane recursion. -/
theorem topBoxPlaneClippedPair_eq_plane {N : ℕ} {d : ℝ} (hd : d ≤ N) (hd₂ : 2 < d)
    (v : ℝ) (hv : v < 32) (s : ℕ) :
    topBoxPlaneClippedPair N v s d = planeTopBareCarry v s + planeTopClippedFastPair v s d := by
  apply Prod.ext
  · exact topBoxPlaneClippedPair_quartic_eq_plane hd hd₂ v hv s
  · change _ = 0 + _
    rw [zero_add]
    exact topBoxPlaneClippedPair_kinetic_eq_plane hd hd₂ v hv s

/-- The actual mass-zero finite-torus first-step quartic and kinetic
readouts tend to the corresponding bare-plus-connected plane readouts. -/
theorem topPair_tendsto_plane :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ, |v| < r →
      Tendsto (fun n => (ell n (finitePotential n v 1), ratio n (finitePotential n v 1))) atTop
        (𝓝 ((v : ℂ) + planeEll (planeFastContribution 0 (planeBare (plaquetteParameter v))),
          planeRatio (planeFastContribution 0 (planeBare (plaquetteParameter v))))) := by
  obtain ⟨r, hr, h⟩ := topPair_tendsto_plane_of_window_transport
  refine ⟨min r 1, lt_min hr one_pos, fun v hv => h v (hv.trans_le (min_le_left ..)) ?_⟩
  intro s d hd₂
  obtain ⟨N, hN⟩ := exists_nat_ge d
  have hv32 : v < 32 := (le_abs_self v).trans_lt (by
    have := hv.trans_le (min_le_right r 1)
    linarith)
  rw [← topBoxPlaneClippedPair_eq_plane hN hd₂ v hv32 s]
  exact topClippedPair_tendsto_boxContour hN v s

end TiltedIsing.Impl.Reference.GMT17Native
