-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantSmoothedQuadrature
public import TiltedIsing.Impl.Transfer.DeletedDeterminantSmoothingIntegral
public import TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationEstimates
import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGeometry
import Mathlib.Tactic

/-! # The deleted determinant asymptotic for the actual dressed symbol -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set MeasureTheory

private theorem rgTorusVolume_le_of_shape (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hT : rgTorusShapeNorm T ≤ H) :
    (rgTorusVolume T : ℝ) ≤ (H^2/2) * (T.scale : ℝ)^2 := by
  let B := T.basis
  let N : ℝ := T.scale
  let a : ℝ := B.a / N
  let b : ℝ := B.b / N
  let c : ℝ := B.c / N
  let d : ℝ := B.d / N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hnorm : Real.sqrt (a^2+b^2+c^2+d^2) ≤ H :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hT
  have hnormSq : a^2+b^2+c^2+d^2 ≤ H^2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ a^2+b^2+c^2+d^2 by positivity),
      Real.sqrt_nonneg (a^2+b^2+c^2+d^2)]
  have hdet : |a*d-b*c| ≤ H^2/2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (a+d), sq_nonneg (a-d), sq_nonneg (b+c), sq_nonneg (b-c)]
  have he : a*d-b*c = ((B.a*B.d-B.b*B.c : ℤ) : ℝ)/N^2 := by
    simp only [a,b,c,d,Int.cast_sub,Int.cast_mul]
    field_simp
  rw [he, abs_div, abs_of_nonneg (sq_nonneg N)] at hdet
  have hv : (rgTorusVolume T : ℝ) = |((B.a*B.d-B.b*B.c : ℤ) : ℝ)| := by
    change (((B.a*B.d-B.b*B.c).natAbs : ℕ) : ℝ) = _
    rw [← Int.cast_abs]
    have h := congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs (B.a * B.d - B.b * B.c))
    simpa only [Int.cast_natCast] using h
  rw [hv]
  exact (div_le_iff₀ (by positivity : 0 < N^2)).mp hdet

private theorem rgDressedFourierDispersion_centers_ne
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup y)) ≠
      rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup y)) := by
  let a := physicalDispersionPlusCenter (F.physicalSetup y)
  let b := physicalDispersionMinusCenter (F.physicalSetup y)
  obtain ⟨δ, hδ, hsep⟩ := F.toSmall.uniformZeroSeparation
  have hδsep : δ ≤ momentumTorusDistance a b := hsep y
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (a.1 : AddCircle (2*Real.pi)) = b.1 at h₁
  change (a.2 : AddCircle (2*Real.pi)) = b.2 at h₂
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  have hzero : momentumTorusDistance a b ≤ 0 := by
    unfold momentumTorusDistance
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨i,j,rfl⟩
      exact momentumNorm_nonneg _
    · refine ⟨m,n,?_⟩
      have he : (a.1-b.1-2*Real.pi*(m:ℝ), a.2-b.2-2*Real.pi*(n:ℝ)) = (0 : ℝ × ℝ) := by
        rw [zsmul_eq_mul] at hm hn
        apply Prod.ext
        · change a.1-b.1-2*Real.pi*(m:ℝ) = 0
          linarith
        · change a.2-b.2-2*Real.pi*(n:ℝ) = 0
          linarith
      rw [he]
      simp [momentumNorm]
  exact (not_lt_of_ge (hδsep.trans hzero)) hδ

/-- Statement for eq. (5.46) [`eq:deleted-determinant-comparison`] (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]).
The fixed matched member comes from the source exact-two-zero family. The
pressure is the normalized Haar integral of the logarithm of this dispersion.
For shape bound H, the constants precede every sufficiently large torus, every
shift and every choice of ties in the nearest-mode selection. Exactly those two
modes are deleted, including when either one lies at a zero on the grid. -/
theorem rgDressedDeletedDeterminant_comparison
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (H : ℝ) (hH : 0 < H) :
    let P := F.physicalSetup y
    let D := rgDressedFourierDispersion P
    let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
    let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (θ : ℝ × ℝ) (k₁ k₂ : FourierTorus),
        IsNearestRgMomentum T.basis θ p₁ k₁ → IsNearestRgMomentum T.basis θ p₂ k₂ →
        let scale := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
        C⁻¹ * scale ≤ ‖deletedDeterminant T.basis θ D k₁ k₂‖ ∧
          ‖deletedDeterminant T.basis θ D k₁ k₂‖ ≤ C * scale := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  intro P D p₁ p₂
  have hsep : 0 < dist p₁ p₂ := dist_pos.mpr (rgDressedFourierDispersion_centers_ne F y)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max (2*H) (4*Real.pi*H / dist p₁ p₂))
  obtain ⟨A,hA,hgrid⟩ := rgDressedDeletedGrid_log_eq_smoothed_sum F y H hH
  obtain ⟨B,hB,hquad⟩ := rgDressedQuarticLog_gridQuadrature F y hH
  obtain ⟨E,hE,hint⟩ := rgDressedQuarticLog_integral_sub_logNorm F y
  let R := E * (H^2/2) / (2*Real.pi)^2
  let C := A+B+R
  refine ⟨Real.exp C, Real.exp_pos _, N₀, ?_⟩
  intro T hT hN θ k₁ k₂ hk₁ hk₂
  let N : ℝ := T.scale
  have hNr : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hNrge : (N₀ : ℝ) ≤ N := by
    change (N₀ : ℝ) ≤ ((T.scale : ℕ) : ℝ)
    exact_mod_cast hN
  have hlarge := hN₀.trans_le hNrge
  have hlarge₁ : 2*H < N := (le_max_left _ _).trans_lt hlarge
  have hlarge₂ : 4*Real.pi*H / dist p₁ p₂ < N := (le_max_right _ _).trans_lt hlarge
  have hsepN : 2 * (2*Real.pi * (H/N)) < dist p₁ p₂ := by
    have h : 4*Real.pi*H/N < dist p₁ p₂ :=
      (div_lt_iff₀ hNr).mpr (by linarith [(div_lt_iff₀ hsep).mp hlarge₂])
    convert h using 1
    ring
  have hne := nearestRgMomentum_ne_of_separated_zeros T hT θ hsepN hk₁ hk₂
  have hzero (q) : D q = 0 → q = p₁ ∨ q = p₂ :=
    (rgDressedFourierDispersion_zero_iff F y q).mp
  have hDt := (deletedDeterminant_log_eq_sum_of_nearestRgMomentum T.basis θ D hzero hk₁ hk₂).1
  have hg := hgrid T hT θ k₁ k₂ hk₁ hk₂ hne
  have hq := hquad T hT hlarge₁ θ
  let f := fun k => rgQuarticLogRegularization N⁻¹ (D k)
  let l := fun k => Real.log ‖D k‖
  let G := ∑ k ∈ rgMomentumGrid T.basis θ, f k
  let V : ℝ := rgTorusVolume T
  let area := (2*Real.pi)^2
  let b := (V/area) * ∫ k, f k
  let p := dispersionPressure D
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have ha : 0 < area := by dsimp [area]; positivity
  have hp : p = (∫ k, l k)/area :=
    dispersionPressure_eq_fourierTorusIntegral D (rgDressedFourierDispersion_continuous F y).measurable
  have he := hint N⁻¹ (inv_pos.mpr hNr)
  have heq : b - V*p = (V/area) * ((∫ k, f k) - ∫ k, l k) := by
    rw [hp]
    dsimp [b]
    ring
  have hEbound : |b - V*p| ≤ R := by
    rw [heq, abs_of_nonneg (mul_nonneg (div_nonneg hv ha.le) he.2.1)]
    refine (mul_le_mul_of_nonneg_left he.2.2 (div_nonneg hv ha.le)).trans ?_
    have hVN : V / N^2 ≤ H^2/2 := (div_le_iff₀ (by positivity)).mpr (rgTorusVolume_le_of_shape T H hH hT)
    calc
      (V/area) * (E*N⁻¹^2) = (E/area) * (V/N^2) := by rw [inv_pow]; ring
      _ ≤ E/area * (H^2/2) := mul_le_mul_of_nonneg_left hVN (div_nonneg hE ha.le)
      _ = R := by dsimp [R,area]; ring
  let L := Real.log ‖deletedDeterminant T.basis θ D k₁ k₂‖
  have hg' : |L - (2*Real.log N + G)| ≤ A := hg
  have hq' : |G-b| ≤ B := hq
  have hlog : |L - V*p - 2*Real.log N| ≤ C := by
    rw [show L - V*p - 2*Real.log N =
      (L-(2*Real.log N+G)) + (G-b) + (b-V*p) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hg' hq')) hEbound)
  exact deletedDeterminant_comparison_of_logQuadrature hDt T.scale.pos hlog

/-- Statement for the prefactor clause of Lemma 5.38 [`lem:deleted-determinant-comparison`]. The actual last-mode data select the deleted modes and
carry the prefactor identity eq. (5.43) [`eq:last-mode-prefactor`]. The normalization is the
source's exp(V(p_D + Re Δ)). The same constant works for every unit twist
and every bounded shape of sufficiently large scale. -/
theorem rgDressedLastModePrefactor_comparison
    (F : DressedDispersionSourceExactZeroFamily)
    (z : DressedSourceParameter F.s₀.1 F.bStar)
    (H ρ : ℝ) (hH : 0 < H) :
    let D := rgDressedFourierDispersion (F.physicalSetup z)
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (y : Fin 3 → ℂ) (Δ Z₀ : ℂ) (data : WitnessLastModeZeroSource T y D Δ Z₀ ρ),
        C⁻¹ * rgDeletedDeterminantNormalization T D Δ ≤ ‖data.prefactor‖ ∧
          ‖data.prefactor‖ ≤ C * rgDeletedDeterminantNormalization T D Δ := by
  intro D
  let p₁ := rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup z))
  let p₂ := rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup z))
  have hsep : p₁ ≠ p₂ := rgDressedFourierDispersion_centers_ne F z
  obtain ⟨C, hC, N₀, h⟩ := rgDressedDeletedDeterminant_comparison F z H hH
  refine ⟨C * Real.exp ρ, by positivity, N₀, ?_⟩
  intro T hT hN y Δ Z₀ data
  let T' := rgKasteleynModeTorus T
  let θ := rgKasteleynModeShift T y
  have hshape : rgTorusShapeNorm T' ≤ H := (rgKasteleynModeTorus_shapeNorm T).trans_le hT
  have hv : rgTorusVolume T' = rgTorusVolume T := rgKasteleynModeBasis_volume T.basis
  have hzero (k : FourierTorus) : D k = 0 ↔ k = p₁ ∨ k = p₂ :=
    rgDressedFourierDispersion_zero_iff F z k
  have hplus := (hzero data.plusZero).mp ((data.zeros _).mpr (Or.inl rfl))
  have hminus := (hzero data.minusZero).mp ((data.zeros _).mpr (Or.inr rfl))
  have hdistinct : data.plusZero ≠ data.minusZero := by
    intro heq
    have h₁ := (data.zeros p₁).mp ((hzero _).mpr (Or.inl rfl))
    have h₂ := (data.zeros p₂).mp ((hzero _).mpr (Or.inr rfl))
    rw [← heq, or_self] at h₁ h₂
    exact hsep (h₁.trans h₂.symm)
  let S := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
  let M := deletedDeterminant (rgKasteleynModeBasis T.basis) θ D data.plusMode data.minusMode
  have hgrid (u v : FourierTorus)
      (hu : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) θ p₁ u)
      (hv' : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) θ p₂ v) :
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) θ D u v
      C⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C*S := by
    intro Dt
    let S' := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T' * dispersionPressure D)
    have hb : C⁻¹ * S' ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C*S' := h T' hshape hN θ u v hu hv'
    have he : S' = S := by dsimp only [S', S]; rw [hv]
    exact he ▸ hb
  have hM : C⁻¹ * S ≤ ‖M‖ ∧ ‖M‖ ≤ C*S := by
    rcases hplus with h₁ | h₁ <;> rcases hminus with h₂ | h₂
    · exact (hdistinct (h₁.trans h₂.symm)).elim
    · exact hgrid data.plusMode data.minusMode
        (h₁ ▸ data.plusMode_nearest) (h₂ ▸ data.minusMode_nearest)
    · have h := hgrid data.minusMode data.plusMode
        (h₂ ▸ data.minusMode_nearest) (h₁ ▸ data.plusMode_nearest)
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) θ D data.minusMode data.plusMode
      have hb : C⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C*S := h
      have he : Dt = M := by
        simp only [Dt, M, deletedDeterminant]
        rw [Finset.pair_comm]
      exact he ▸ hb
    · exact (hdistinct (h₁.trans h₂.symm)).elim
  exact norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hC hM.1 hM.2
    data.prefactor_formula

end TiltedIsing.Impl.Transfer
end
