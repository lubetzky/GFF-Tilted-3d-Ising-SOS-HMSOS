-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointMass
public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
import all TiltedIsing.Impl.Reference.GMT17NativeChartEndpoint
import all TiltedIsing.Impl.Reference.GMT17NativeChartEndpointMass
import Mathlib.Tactic

/-! # The native bare interaction in the physical endpoint carrier

The lattice coefficient removes the external cell Fermi character.
Reapplying the common Fermi decomposition restores the original
checkerboard coefficient of the plaquette and all proper contours.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG

/-- Bare lattice coefficients before inserting the two cell Fermi characters. -/
@[expose] noncomputable def chartCellBareLatticeCoefficient (a : ℝ) (n : ℕ)
    (γ : Fin n → Fin 4) (x : Fin n → Position) : ℂ :=
  ((n.factorial : ℂ) * chartBareGeometryAt a n (fun i => chartCellSite (γ i) (x i))) *
    ∏ i, chartCellWeight (γ i) 0

private theorem chartCellBareLatticeCoefficient_mul_phase (a : ℝ) (n : ℕ)
    (γ : Fin n → Fin 4) (x : Fin n → Position) :
    chartCellBareLatticeCoefficient a n γ x * infraredFermiPhase chartCellFermi γ x =
      (chartCellBare a).value n (fun i => (γ i, JetMultiIndex.zero)) x := by
  have h (i : Fin n) := chartCellWeight_add (γ i) 0 (x i)
  simp only [zero_add] at h
  have hp : infraredFermiPhase chartCellFermi γ x =
      ∏ i, renormalizedLatticeCharacter
        (infraredSignedMomentum (γ i) (chartCellFermi (infraredLabelFlavor (γ i)))) (x i) := by
    unfold infraredFermiPhase renormalizedLatticeCharacter
    rw [← Complex.exp_sum, Finset.mul_sum]
  rw [chartCellBareLatticeCoefficient, hp, mul_assoc, ← Finset.prod_mul_distrib]
  simp [chartCellBare, ← h]

private theorem chartCellBareLatticeCoefficient_eq_zero_of_not_even (a : ℝ) (n : ℕ)
    (γ : Fin n → Fin 4) (x : Fin n → Position) (h : ¬ (2 ≤ n ∧ Even n)) :
    chartCellBareLatticeCoefficient a n γ x = 0 := by
  simp [chartCellBareLatticeCoefficient, chartBareGeometryAt, h]

private theorem chartCellBareLatticeCoefficient_mem_displacements (a : ℝ)
    {n m : ℕ} (hn : 2 * (m + 1) = n) (γ : Fin n → Fin 4) (x : Fin n → Position)
    (hcoeff : chartCellBareLatticeCoefficient a n γ x ≠ 0) (i j : Fin n) :
    chartCellSite (γ i) (x i) - chartCellSite (γ j) (x j) ∈ planeBareDisplacements m := by
  subst n
  have hval := mul_ne_zero hcoeff
    (show infraredFermiPhase chartCellFermi γ x ≠ 0 from Complex.exp_ne_zero _)
  rw [chartCellBareLatticeCoefficient_mul_phase, ← norm_ne_zero_iff, chartCellBare_value_norm] at hval
  have hv := right_ne_zero_of_mul hval
  have hplane : planeBare a m (chartPinnedPlaneWord γ x) ≠ 0 := norm_ne_zero_iff.mp hv
  have hU := right_ne_zero_of_mul (planeBare_eq_coordinate_pow_mul a m _ ▸ hplane)
  exact planeBareUnit_sub_mem_displacements hU i j

private theorem chartCellBareLatticeCoefficient_moment_summable (a : ℝ) (k r : ℕ)
    (γ : Fin (k + 1) → Fin 4) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      ‖chartCellBareLatticeCoefficient a (k + 1) γ x.val‖ * (1 + rgAnchoredTupleLength x) ^ r) := by
  classical
  by_cases hk : 2 ≤ k + 1 ∧ Even (k + 1)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (m + 1) = k + 1 := ⟨(k + 1) / 2 - 1, chartDegree _ hk⟩
    let S := (planeBareDisplacements m).image (fun d => chartSiteCell (chartCellSite (γ 0) 0 + d))
    let P := Set.Finite.pi' (fun _ : Fin (k + 1) => S.finite_toSet)
    apply summable_of_ne_finset_zero
      (s := (P.preimage (Set.injOn_of_injective Subtype.val_injective)).toFinset)
    intro x hx
    by_contra hn
    have hcoeff : chartCellBareLatticeCoefficient a _ γ x.val ≠ 0 := by
      intro hz
      exact hn (by simp [hz])
    apply hx
    rw [Set.Finite.mem_toFinset]
    intro i
    have hp := chartCellBareLatticeCoefficient_mem_displacements a hm γ x.val hcoeff i 0
    rw [x.property] at hp
    refine Finset.mem_image.mpr ⟨_, hp, ?_⟩
    change chartSiteCell (chartCellSite (γ 0) (0, 0) +
      (chartCellSite (γ i) (x.val i) - chartCellSite (γ 0) (0, 0))) = x.val i
    rw [add_sub_cancel, chartSiteCell_cellSite]
  · exact summable_zero.congr fun x => by
      simp [chartCellBareLatticeCoefficient_eq_zero_of_not_even a _ γ x.val hk]

private theorem chartCellFermi_separated (ω ω' : Fin 2) (h : ω ≠ ω') :
    2 * (Real.pi / 4) < momentumTorusDistance (chartCellFermi ω) (chartCellFermi ω') := by
  suffices hdist : Real.pi ≤ momentumTorusDistance (chartCellFermi ω) (chartCellFermi ω') by
    linarith [Real.pi_pos]
  unfold momentumTorusDistance
  apply le_csInf
  · refine ⟨_, ⟨0, 0, rfl⟩⟩
  · rintro _ ⟨m, n, rfl⟩
    have hnorm (x y : ℝ) : |x| ≤ momentumNorm (x, y) := by
      unfold momentumNorm
      exact le_trans (le_of_eq (Real.sqrt_sq_eq_abs x).symm)
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y)))
    refine le_trans ?_ (hnorm _ _)
    have hp (c : ℤ) (hc : c ≠ 0) : Real.pi ≤ |Real.pi * (c : ℝ)| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have hu : (1 : ℤ) ≤ |c| := by
        rcases le_total 0 c with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h] <;> omega
      have huv : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hu
      simpa only [mul_one] using mul_le_mul_of_nonneg_left huv Real.pi_pos.le
    fin_cases ω <;> fin_cases ω' <;> try contradiction
    · have hc : (-1 : ℤ) - 2 * m ≠ 0 := by omega
      convert hp _ hc using 2
      simp [chartCellFermi]
      ring
    · have hc : (1 : ℤ) - 2 * m ≠ 0 := by omega
      convert hp _ hc using 2
      simp [chartCellFermi]
      ring

/-- GMT17's bare checkerboard action as a physical quasi-particle
interaction, with representatives at distance at least π on the torus. -/
@[expose] noncomputable def chartPhysicalBare (a : ℝ) : RenormalizedQuasiparticleInteraction where
  lattice :=
    { coefficient := chartCellBareLatticeCoefficient a
      translation_invariant := by
        intro n γ x t
        simp only [chartCellBareLatticeCoefficient, chartCellSite_add, chartBareGeometryAt_translate]
      alternating := by
        intro n i j hij γ x
        change chartCellBareLatticeCoefficient a n (γ ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) = _
        let σ := Equiv.swap i j
        let pos := fun u => chartCellSite (γ u) (x u)
        let wt := fun u => chartCellWeight (γ u) 0
        change ((n.factorial : ℂ) * chartBareGeometryAt a n (pos ∘ σ)) * (∏ u, wt (σ u)) =
          -(((n.factorial : ℂ) * chartBareGeometryAt a n pos) * ∏ u, wt u)
        rw [chartBareGeometryAt_perm, Equiv.prod_comp σ wt]
        simp [σ, Equiv.Perm.sign_swap hij]
      moment_summable := by
        intro k γ r
        exact chartCellBareLatticeCoefficient_moment_summable a k r γ }
  balanced := by
    intro n γ hb x
    have hz := (chartCellBare a).support n (fun i => (γ i, JetMultiIndex.zero))
      (fun h => hb h.2.2) x
    rw [← chartCellBareLatticeCoefficient_mul_phase] at hz
    exact (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
  fermiPoint := chartCellFermi
  radius := Real.pi / 4
  radius_pos := by positivity
  separated := by
    exact chartCellFermi_separated

theorem chartPhysicalBare_toJetKernel (a : ℝ) :
    (chartPhysicalBare a).toJetKernel = chartCellBare a := by
  apply JetKernel.ext_value
  funext n l x
  by_cases hl : ∀ i, (l i).2 = JetMultiIndex.zero
  · have he : l = fun i => ((l i).1, JetMultiIndex.zero) := by
      funext i
      exact Prod.ext rfl (hl i)
    by_cases hn : 2 ≤ n
    · rw [he, RenormalizedQuasiparticleInteraction.toJetKernel_zeroJets _ _ hn]
      change chartCellBareLatticeCoefficient a n _ x * infraredFermiPhase chartCellFermi _ x = _
      exact chartCellBareLatticeCoefficient_mul_phase a n _ x
    · have hz := (chartCellBare a).support n l (fun h => hn h.1) x
      simp [RenormalizedQuasiparticleInteraction.toJetKernel, hn, hz]
  · have he : ∃ i, (l i).2 ≠ JetMultiIndex.zero := not_forall.mp hl
    rw [RenormalizedQuasiparticleInteraction.toJetKernel_derivative _ _ _ he]
    simp [chartCellBare, hl]

end TiltedIsing.Impl.Reference.GMT17Native
