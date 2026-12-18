-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTrajectory
public import TiltedIsing.Impl.Reference.GMT17NativePlaneBareReadout
import Mathlib.Tactic

/-! # Successive readouts of the native plane step

These identities use the grouped coefficients of (6.52) as the only
shell outputs. The order-one no-fast term is the carried action.
The first kinetic readout comes entirely from contractions, because
the bare quadratic kernel is zero. The second shell then uses that
generated ratio in both its covariance and its preparation.

For comparison, `topVacuum_and_firstRatio` is the finite vacuum and
first ratio result, `topPair_order_bound` bounds the two finite
readouts on each connected order, and
`nativeChargedLiftCumulant_tendsto_plane` handles fixed lifted
insertions in the auxiliary charged determinant. The identities
below concern the plane Pfaffian series itself.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The raw fast coefficients, used below at the bare top shell.
Evaluation uses the sums of `PlaneRawConnectedUpdate`. -/
noncomputable def planeFastContribution (j : ℕ) (K : PlaneKernel) : PlaneKernel :=
  fun m w => ∑' s, planeRawConnectedOrder j K s m w

theorem planeRawConnectedUpdate_eq_add_of_update {j : ℕ} {K U : PlaneKernel}
    (h : PlaneRawConnectedUpdate j K U) : U = planePrepared K + planeFastContribution j K := by
  funext m w
  exact planeRawConnectedUpdate_apply h m w

theorem planeGroupedFastContribution_top (K : ℕ → PlaneKernel) :
    planeGroupedFastContribution K 0 = planeFastContribution 0 (K 0) := rfl

theorem planeGroupedConnectedUpdate_eq_add_of_update {K : ℕ → PlaneKernel} {j : ℕ}
    {U : PlaneKernel} (h : PlaneGroupedConnectedUpdate K j U) :
    U = planePrepared (K j) + planeGroupedFastContribution K j := by
  funext m w
  exact planeGroupedConnectedUpdate_apply h m w

/-- The first-direction signed coefficient used in the two shell
readouts. The factor `-i` of (6.21) cancels the Fourier derivative's
factor `i`. -/
theorem planeRatio_eq_spatial (K : PlaneKernel) :
    planeRatio K = ∑' r, (r.1 : ℂ) * fermiPhase 0 r * planeRootedQuadratic K 0 r := by
  unfold planeRatio planeKineticA
  rw [← tsum_mul_left]
  apply tsum_congr
  intro r
  unfold planeSineTerm
  calc
    _ = (-Complex.I * Complex.I) * ((r.1 : ℂ) * fermiPhase 0 r * planeRootedQuadratic K 0 r) :=
      by ring
    _ = _ := by simp [neg_mul, Complex.I_mul_I]

private theorem first_fermiPhase (r : Position) : fermiPhase 0 r = 1 := by
  simp [fermiPhase, fermiPoint, positionCharacter]

private theorem kinetic_ratio_moment (K : PlaneKernel) (r : Position) :
    (r.1 : ℂ) * fermiPhase 0 r * planeKineticKernel K ![(0, 0), (-r, 0)] =
      ((if r = e₁ then 1 else 0) + (if r = -e₁ then 1 else 0)) *
        (-Complex.I * planeKineticA K 0 / 2) := by
  by_cases hp : r = e₁
  · subst r
    simp [planeKineticKernel, planeDifferenceWeight, first_fermiPhase, e₁, e₂]
    ring
  by_cases hm : r = -e₁
  · subst r
    simp [planeKineticKernel, planeDifferenceWeight, first_fermiPhase, e₁, e₂]
    ring
  by_cases hq : r = e₂
  · subst r
    simp [planeKineticKernel, planeDifferenceWeight, e₁, e₂]
  by_cases hn : r = -e₂
  · subst r
    simp [planeKineticKernel, planeDifferenceWeight, e₁, e₂]
  have hp' : -r ≠ -e₁ := fun h => hp (neg_injective h)
  have hm' : -r ≠ e₁ := fun h => hm (neg_eq_iff_eq_neg.mp h)
  have hq' : -r ≠ -e₂ := fun h => hq (neg_injective h)
  have hn' : -r ≠ e₂ := fun h => hn (neg_eq_iff_eq_neg.mp h)
  simp [planeKineticKernel, planeDifferenceWeight, hp, hm, hp', hm', hq', hn']

private theorem kinetic_ratio_hasSum (K : PlaneKernel) :
    HasSum (fun r : Position => (r.1 : ℂ) * fermiPhase 0 r *
      planeKineticKernel K ![(0, 0), (-r, 0)]) (planeRatio K) := by
  let c := -Complex.I * planeKineticA K 0 / 2
  have hsum := (hasSum_ite_eq e₁ c).add (hasSum_ite_eq (-e₁) c)
  have hsum' : HasSum (fun r : Position => (r.1 : ℂ) * fermiPhase 0 r *
      planeKineticKernel K ![(0, 0), (-r, 0)]) (c + c) := by
    apply hsum.congr_fun
    intro r
    rw [kinetic_ratio_moment, add_mul]
    simp only [ite_mul, one_mul, zero_mul, c]
  convert hsum' using 1
  unfold c planeRatio
  ring

private theorem plane_ratio_hasSum_of_summable {K : PlaneKernel}
    (h : PlaneReadoutsSummable K) :
    HasSum (fun r : Position => (r.1 : ℂ) * fermiPhase 0 r *
      planeRootedQuadratic K 0 r) (planeRatio K) := by
  have hs := ((h.2 0).2.1.hasSum).mul_left (-Complex.I)
  apply hs.congr_fun
  intro r
  unfold planeSineTerm
  calc
    _ = (-Complex.I * Complex.I) * ((r.1 : ℂ) * fermiPhase 0 r * planeRootedQuadratic K 0 r) :=
      by simp [neg_mul, Complex.I_mul_I]
    _ = _ := by ring

/-- The kinetic subtraction of (6.46) removes the incoming diagonal
ratio before field rescaling, using the signs of (6.21). -/
theorem planePrepared_ratio_hasSum_zero_of_summable {K : PlaneKernel}
    (h : PlaneReadoutsSummable K) :
    HasSum (fun r : Position => (r.1 : ℂ) * fermiPhase 0 r *
      planeRootedQuadratic (planePrepared K) 0 r) 0 := by
  have hs := ((plane_ratio_hasSum_of_summable h).sub (kinetic_ratio_hasSum K)).mul_left
    (1 + planeRatio K)⁻¹
  rw [sub_self, mul_zero] at hs
  apply hs.congr_fun
  intro r
  simp only [planeRootedQuadratic, planePrepared]
  ring

/-- The outgoing kinetic ratio is the signed sine readout of the
grouped contraction. The prepared carry has zero ratio. -/
theorem planeRatio_output_of_steps {j : ℕ} {K : ℕ → PlaneKernel} {V : PlaneKernel} {w u : ℝ}
    (h : PlaneTrajectoryStep j K (K (j + 1)) w) (hu : PlaneTrajectoryStep (j + 1) K V u) :
    planeRatio (K (j + 1)) = planeRatio (planeGroupedFastContribution K j) := by
  have hs := (plane_ratio_hasSum_of_summable hu.spatialSums).sub
    (planePrepared_ratio_hasSum_zero_of_summable h.spatialSums)
  rw [sub_zero] at hs
  have hterm : HasSum (fun r : Position => (r.1 : ℂ) * fermiPhase 0 r *
      planeRootedQuadratic (planeGroupedFastContribution K j) 0 r) (planeRatio (K (j + 1))) := by
    apply hs.congr_fun
    intro r
    have hconnected := planeGroupedConnectedUpdate_eq_add_of_update h.connected
    rw [hconnected]
    simp only [planeRootedQuadratic, Pi.add_apply, mul_add, add_sub_cancel_left]
  rw [planeRatio_eq_spatial (planeGroupedFastContribution K j), hterm.tsum_eq]

private theorem signed_quartic_term_of_update {j : ℕ} {K : ℕ → PlaneKernel} {U : PlaneKernel}
    (h : PlaneGroupedConnectedUpdate K j U) (x : Position × Position × Position) :
    planeQuarticTerm U x =
      (1 + planeRatio (K j))⁻¹ ^ 2 * planeQuarticTerm (K j) x +
        planeQuarticTerm (planeGroupedFastContribution K j) x := by
  have hc (w : Fin 4 → Leg) :
      U 1 w = (1 + planeRatio (K j))⁻¹ ^ 2 * K j 1 w + planeGroupedFastContribution K j 1 w :=
    planeGroupedConnectedUpdate_apply h 1 w
  simp only [planeQuarticTerm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hc]
  ring

/-- The signed outgoing quartic is the normalized carried quartic plus
the signed localization of the grouped fast contribution. -/
theorem planeEll_output_of_steps {j : ℕ} {K : ℕ → PlaneKernel} {V : PlaneKernel} {w u : ℝ}
    (h : PlaneTrajectoryStep j K (K (j + 1)) w) (hu : PlaneTrajectoryStep (j + 1) K V u) :
    planeEll (K (j + 1)) = (w : ℂ) + planeEll (planeGroupedFastContribution K j) := by
  let c := (1 + planeRatio (K j))⁻¹ ^ 2
  have hdiff : HasSum (fun x => planeQuarticTerm (K (j + 1)) x - c * planeQuarticTerm (K j) x)
      (planeEll (K (j + 1)) - c * planeEll (K j)) :=
    hu.spatialSums.1.hasSum.sub (h.spatialSums.1.hasSum.mul_left c)
  have hterm (x : Position × Position × Position) :
      planeQuarticTerm (K (j + 1)) x - c * planeQuarticTerm (K j) x =
        planeQuarticTerm (planeGroupedFastContribution K j) x := by
    rw [signed_quartic_term_of_update h.connected]
    exact add_sub_cancel_left _ _
  have hsum := (hdiff.congr_fun (fun x => (hterm x).symm)).tsum_eq
  have hcarry : c * planeEll (K j) = (w : ℂ) := by
    rw [← h.quartic, planeNormalizedQuartic, div_eq_mul_inv]
    dsimp only [c]
    rw [inv_pow, mul_comm]
  change planeEll (planeGroupedFastContribution K j) = _ at hsum
  rw [hcarry] at hsum
  rw [hsum, add_sub_cancel]

/-- Exact increment (6.53) with the term from the outgoing square
divisor separated from the signed fast contribution. -/
theorem planeQuartic_increment_of_steps {j : ℕ} {K : ℕ → PlaneKernel} {V : PlaneKernel} {w u : ℝ}
    (h : PlaneTrajectoryStep j K (K (j + 1)) w) (hu : PlaneTrajectoryStep (j + 1) K V u) :
    let z := planeRatio (planeGroupedFastContribution K j)
    (u : ℂ) - (w : ℂ) =
      (planeEll (planeGroupedFastContribution K j) - (w : ℂ) * (2 * z + z ^ 2)) /
        (1 + z) ^ 2 := by
  dsimp only
  rw [← planeRatio_output_of_steps h hu, ← hu.quartic, planeNormalizedQuartic,
    planeEll_output_of_steps h hu]
  field_simp [hu.dressing.1]
  ring

/-- The initial readout is fixed by the phased bare plaquette, before
integrating any shell. -/
theorem HasPlaneTrajectory.initial {a : ℝ} {w : ℕ → ℝ} (h : HasPlaneTrajectory a w) :
    w 0 = bareCoordinate a := by
  obtain ⟨K, hK, hstep⟩ := h
  have hw := (hstep 0).quartic
  rw [hK, planeNormalizedQuartic, planeRatio_bare, planeEll_bare, add_zero, one_pow, div_one] at hw
  exact Complex.ofReal_injective hw.symm

/-- The top order comparison exposes the original absolute sums on
the initial kernel of every grouped trajectory. -/
theorem HasPlaneTrajectory.raw_top_update {a : ℝ} {w : ℕ → ℝ} (h : HasPlaneTrajectory a w) :
    PlaneRawConnectedUpdate 0 (planeBare a)
      (planeBare a + planeFastContribution 0 (planeBare a)) := by
  obtain ⟨K, hK, hstep⟩ := h
  have ht := planeGroupedConnectedUpdate_top.mp (hstep 0).connected
  have heq := planeRawConnectedUpdate_eq_add_of_update ht
  rw [hK] at ht heq
  rw [planePrepared_bare] at heq
  rw [← heq]
  exact ht

/-- The first two generated pairs use the same ordered spatial readouts
as (6.33) and (6.21). In the second shell the input and its ratio are
exactly those generated by the top shell. -/
theorem HasPlaneTrajectory.first_two_readouts {a : ℝ} {w : ℕ → ℝ}
    (h : HasPlaneTrajectory a w) :
    let B := planeBare a
    let R₁ := planeFastContribution 0 B
    let U₁ := B + R₁
    let R₂ := planeGroupedFastContribution (fun j => if j = 0 then B else U₁) 1
    let U₂ := planePrepared U₁ + R₂
    (planeEll U₁, planeRatio U₁) = ((bareCoordinate a : ℂ) + planeEll R₁, planeRatio R₁) ∧
    (planeEll U₂, planeRatio U₂) = ((w 1 : ℂ) + planeEll R₂, planeRatio R₂) ∧
    (w 1 : ℂ) = planeNormalizedQuartic U₁ ∧
    (w 2 : ℂ) = planeNormalizedQuartic U₂ := by
  have hinit := h.initial
  obtain ⟨K, hK, hstep⟩ := h
  let B := planeBare a
  let R₁ := planeFastContribution 0 B
  let U₁ := B + R₁
  let H : ℕ → PlaneKernel := fun j => if j = 0 then B else U₁
  let R₂ := planeGroupedFastContribution H 1
  let U₂ := planePrepared U₁ + R₂
  have hr₁ : planeGroupedFastContribution K 0 = R₁ := by
    rw [planeGroupedFastContribution_top, hK]
  have h₁ : K 1 = U₁ := by
    have htop := planeGroupedConnectedUpdate_eq_add_of_update (hstep 0).connected
    rw [hr₁, hK, planePrepared_bare] at htop
    exact htop
  have hp : ∀ j ≤ 1, K j = H j := by
    intro j hj
    interval_cases j
    · exact hK
    · exact h₁
  have hr₂ : planeGroupedFastContribution K 1 = R₂ :=
    planeGroupedFastContribution_congr_prefix 1 hp
  have h₂ : K 2 = U₂ := by
    have hnext := planeGroupedConnectedUpdate_eq_add_of_update (hstep 1).connected
    rw [hr₂, h₁] at hnext
    exact hnext
  have hl₁ := planeEll_output_of_steps (hstep 0) (hstep 1)
  have hl₂ := planeEll_output_of_steps (hstep 1) (hstep 2)
  have hz₁ := planeRatio_output_of_steps (hstep 0) (hstep 1)
  have hz₂ := planeRatio_output_of_steps (hstep 1) (hstep 2)
  rw [hr₁] at hz₁
  rw [hr₂] at hz₂ hl₂
  change (planeEll U₁, planeRatio U₁) = ((bareCoordinate a : ℂ) + planeEll R₁, planeRatio R₁) ∧
    (planeEll U₂, planeRatio U₂) = ((w 1 : ℂ) + planeEll R₂, planeRatio R₂) ∧
    (w 1 : ℂ) = planeNormalizedQuartic U₁ ∧ (w 2 : ℂ) = planeNormalizedQuartic U₂
  rw [← h₂, ← h₁]
  rw [hinit, hr₁] at hl₁
  exact ⟨Prod.ext hl₁ hz₁, Prod.ext hl₂ hz₂,
    (hstep 1).quartic.symm, (hstep 2).quartic.symm⟩

/-- Exact first increment. All the terms on the right are defined
directly from the bare kernels and the top-shell grouped Pfaffians. -/
theorem HasPlaneTrajectory.first_increment {a : ℝ} {w : ℕ → ℝ}
    (h : HasPlaneTrajectory a w) :
    let R := planeFastContribution 0 (planeBare a)
    let z := planeRatio R
    (w 1 : ℂ) - (bareCoordinate a : ℂ) =
      (planeEll R - (bareCoordinate a : ℂ) * (2 * z + z ^ 2)) / (1 + z) ^ 2 := by
  have hi := h.initial
  obtain ⟨K, hK, hstep⟩ := h
  have hinc := planeQuartic_increment_of_steps (hstep 0) (hstep 1)
  simpa only [planeGroupedFastContribution_top, hK, hi] using hinc

end TiltedIsing.Impl.Reference.GMT17Native
