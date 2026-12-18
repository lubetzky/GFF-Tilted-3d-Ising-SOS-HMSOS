-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSpectralMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePeriodicGram
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # Gram vectors for the difference of the two actual finite vacua -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped InnerProductSpace

/-- The difference of the two effective site covariances admits Gram
vectors with squared norms bounded by the normalized spectral mass
of the difference. This is the difference *before* masking columns or
multiplying a selected patch. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_effectiveDifference_gram_of_spectralMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (Fchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0) (B : ℝ) (hB : 0 ≤ B) :
    let Γ := torusFirstStepModePeriodLattice T
    let H := EuclideanSpace ℂ (AddChar (HexCoord ⧸ Γ) ℂ)
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O
    let k := torusFirstStepActualModeMomentum G.twist
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites
    (N : ℝ)⁻¹ * (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ, ‖m 1 (k χ) - m 0 (k χ)‖) ≤ B →
    ∃ U V : Fin N → H,
      (∀ a b, C 1 a b - C 0 a b = ⟪U a,V b⟫_ℂ) ∧
      (∀ a, ‖U a‖ ≤ Real.sqrt B) ∧ ∀ b, ‖V b‖ ≤ Real.sqrt B := by
  classical
  intro Γ H N m k C hmass
  let Q := HexCoord ⧸ Γ
  let x (i : Fin N) := torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i)
  let φ := torusFirstStepModeGauge G.twist
  let f (χ : AddChar Q ℂ) := m 1 (k χ) - m 0 (k χ)
  let a (i : Fin N) (χ : AddChar Q ℂ) := φ * χ (-x i)
  let b (i : Fin N) (χ : AddChar Q ℂ) := χ (x i)
  have hφ : ‖φ‖ = 1 := by
    unfold φ torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using (Complex.norm_exp_I_mul_ofReal (-(G.twist 2).arg))
  have ha (i : Fin N) (χ : AddChar Q ℂ) : ‖a i χ‖ ≤ 1 := by
    simp only [a, norm_mul, hφ, χ.norm_apply, mul_one, le_rfl]
  have hb (i : Fin N) (χ : AddChar Q ℂ) : ‖b i χ‖ ≤ 1 := (χ.norm_apply _).le
  obtain ⟨U,V,hUV,hU,hV⟩ := finiteSpectral_gram_of_mass (N : ℝ)⁻¹ B
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hB f a b (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun i χ _ => ha i χ) (fun i χ _ => hb i χ) hmass
  refine ⟨U,V,?_,fun i => by simpa using hU i,fun i => by simpa using hV i⟩
  intro i j
  have hval (l : Fin 2) :
      C l i j = φ * (N : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ, m l (k χ) * χ (-(x i - x j)) := by
    have h := physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier G S O w d hd hangle
      Fchart hscale hO hinside cut hcut hsep r hr l i j
    simpa only [C, φ, N, m, k, x, map_sub] using h
  rw [hval 1, hval 0, ← mul_sub, ← Finset.sum_sub_distrib, ← hUV]
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc]
  have hsum :
      φ * (∑ χ : AddChar Q ℂ,
        (m 1 (k χ) * χ (-(x i - x j)) - m 0 (k χ) * χ (-(x i - x j)))) =
      ∑ χ : AddChar Q ℂ, a i χ * b j χ * f χ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [neg_sub, show x j - x i = -x i + x j by abel, AddChar.map_add_eq_mul]
    simp only [a, b, f]
    ring
  rw [← hsum]
  ring

/-- A padded Gram factor spends the quadratic perturbation in the
exponent. In pressure estimates this applies before the product over
the slots of a large endpoint. -/
theorem vacuumFirstChange_paddedNorm_le_of_sq_le
    {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (h : u^2 ≤ v^2 + x) :
    max 1 u ≤ max 1 v * Real.exp (x/2) := by
  let A := max 1 v
  have hA : 1 ≤ A := le_max_left _ _
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hr : 1 ≤ Real.exp (x/2) := Real.one_le_exp (by positivity)
  have he : 1+x ≤ Real.exp x := Real.add_one_le_exp x |>.trans_eq' (add_comm _ _)
  have ha : 1 ≤ A^2 := by nlinarith
  have hB : u^2 ≤ (A * Real.exp (x/2))^2 := by
    calc
      _ ≤ A^2 + x := h.trans (add_le_add (pow_le_pow_left₀ hv (le_max_right _ _) 2) le_rfl)
      _ ≤ A^2 * (1+x) := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hx]
      _ ≤ A^2 * Real.exp x := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = (A * Real.exp (x/2))^2 := by
        rw [mul_pow, pow_two (Real.exp (x/2)), ← Real.exp_add, add_halves]
  exact max_le ((by simpa only [one_mul] using mul_le_mul hA hr zero_le_one hA') :
    1 ≤ A * Real.exp (x/2)) (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hB)

/-- For an arbitrary residual column mask, and after the full selected
patch matrix, the two finite cutoffs cost at most an additional
`exp (5*B*q)` on the padded Gram product when the patch column
mass is at most three. `B` is the common spectral mass bound on the
cutoff difference. This applies to the mask in the original
first-change determinant. -/
theorem physicalVacuumFirstChange_effectivePatchMix_gram_of_spectralMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (Fchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖) (r : ℝ) (hr : r ≠ 0)
    {q : ℕ} (x z : Fin q → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (A : Matrix (Fin q) (Fin q) ℂ) (hA : ∀ j, ∑ k, ‖A k j‖ ≤ 3) (keep : Fin q → Bool)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U V : Fin q → K) (B : ℝ) (hB : 0 ≤ B) :
    let Γ := torusFirstStepModePeriodLattice T
    let H := EuclideanSpace ℂ (AddChar (HexCoord ⧸ Γ) ℂ)
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O
    let k := torusFirstStepActualModeMomentum G.twist
    let C (j : Fin 2) := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix x z
    (N : ℝ)⁻¹ * (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ, ‖m 1 (k χ) - m 0 (k χ)‖) ≤ B →
    (∀ i j, (C 0 * A) i j = ⟪U i,V j⟫_ℂ) →
    let mixed : Matrix (Fin q) (Fin q) ℂ := fun i j => if keep j then C 1 i j else C 0 i j
    ∃ L R : Fin q → WithLp 2 (K × H),
      (∀ i j, (mixed * A) i j = ⟪L i,R j⟫_ℂ) ∧
      ((∏ i, max 1 ‖L i‖) * ∏ j, max 1 ‖R j‖) ≤
        ((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖V j‖) * Real.exp (5*B*q) := by
  intro Γ H N m k C hmass hgram mixed
  obtain ⟨P,Q,hPQ,hP,hQ⟩ := physicalVacuumFirstChange_effectiveDifference_gram_of_spectralMass
    G S O w d hd hangle Fchart hscale hO hinside cut hcut hsep r hr B hB hmass
  have hdif (i j : Fin q) : (C 1 - C 0) i j = ⟪P (x i),Q (z j)⟫_ℂ := hPQ _ _
  obtain ⟨L,R,hLR,hL,hR⟩ := vacuumFirstChange_patchMix_gram A (C 0) (C 1 - C 0) keep
    U V (P ∘ x) (Q ∘ z) hgram hdif (Real.sqrt B) (Real.sqrt_nonneg _)
    (fun i => hP (x i)) (fun j => hQ (z j))
  have hm : (fun i j => C 0 i j + if keep j then (C 1 - C 0) i j else 0) = mixed := by
    funext i j
    by_cases hk : keep j <;> simp [mixed, hk, Matrix.sub_apply]
  rw [hm] at hLR
  have hl (i : Fin q) : max 1 ‖L i‖ ≤ max 1 ‖U i‖ * Real.exp (B/2) := by
    refine vacuumFirstChange_paddedNorm_le_of_sq_le (norm_nonneg _) (norm_nonneg _) hB ?_
    simpa only [Real.sq_sqrt hB] using hL i
  have hv (j : Fin q) : max 1 ‖R j‖ ≤ max 1 ‖V j‖ * Real.exp (9*B/2) := by
    refine vacuumFirstChange_paddedNorm_le_of_sq_le (norm_nonneg _) (norm_nonneg _) (by positivity) ?_
    refine (hR j).trans (add_le_add le_rfl ?_)
    calc
      _ ≤ (Real.sqrt B * 3)^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hA j) (Real.sqrt_nonneg _)) 2
      _ = 9*B := by rw [mul_pow, Real.sq_sqrt hB]; ring
  refine ⟨L,R,hLR,?_⟩
  refine (mul_le_mul
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hl i))
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hv j))
    (by positivity) (by positivity)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  rw [show ((∏ i, max 1 ‖U i‖) * Real.exp ((q : ℝ)*(B/2))) *
      ((∏ j, max 1 ‖V j‖) * Real.exp ((q : ℝ)*(9*B/2))) =
      ((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖V j‖) *
        (Real.exp ((q : ℝ)*(B/2)) * Real.exp ((q : ℝ)*(9*B/2))) by ring,
    ← Real.exp_add]
  congr 2
  ring

/-- The normalized spectral mass of the exceptional two-cutoff
covariance change can be made smaller than any prescribed pressure
reserve at the selected common scale, uniformly over moving charts,
tori and twists. The scale condition is stated on the first native
shell, which is at half the outer scale. -/
theorem physicalVacuumFirstChange_selectSpectralReserve_of_supportBound
    (support H lo reserve : ℝ)
    (hsupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hreserve : 0 < reserve) :
    ∃ cap > 0, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
      (w : LiquidHoneycombWeights)
      {C : FirstStepFamilyConstants}
      (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
      S.family.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant S.family.source ≤ support →
      S.family.s₀.val ≤ cap →
      S2PhysicalChart S.family S.member O →
      (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
      rgTorusShapeNorm T ≤ H →
      lo ≤ (T.scale : ℝ) * infraredScale (movingNativeChart O).shell 0 →
      let Γ := torusFirstStepModePeriodLattice T
      let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O
      let k := torusFirstStepActualModeMomentum G.twist
      (Fintype.card (HexCoord ⧸ Γ) : ℝ)⁻¹ *
        (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ, ‖m 1 (k χ) - m 0 (k χ)‖) ≤ reserve := by
  obtain ⟨cap₀,hcap₀,I,E,hI,hE,hBounds⟩ :=
    physicalTorusUVNativeBudgets_of_supportBound support hsupport
  let a := (Real.sqrt 2 * I * 2) * lo
  have ha : 0 < a := by dsimp only [a]; positivity
  let K₀ := 128 * I^2 * (4 / (H⁻¹)^2) * (2*H/Real.pi+a⁻¹)^2
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity [Real.pi_pos]
  let cap := min cap₀ (reserve/K₀)
  refine ⟨cap,lt_min hcap₀ (div_pos hreserve hK₀),?_⟩
  intro T G S O w C K hchart hsupport' hscale hO hkernel hshape hsize Γ m k
  have hs := hscale.trans (min_le_left _ _)
  obtain ⟨_,_,_,_,hb⟩ := hBounds C S.family.s₀ hs
  obtain ⟨hInv,hDeriv,hD,hJ,_⟩ :=
    hb w S.family S.member O K hchart hsupport' rfl hO hkernel
  have hsn : infraredScale (movingNativeChart O).shell 0 = O.shell.dStar.val/2 := by
    simp only [infraredScale, pow_zero, div_one]
    rfl
  have hsize' : a ≤ (T.scale : ℝ) * (Real.sqrt 2*I*O.shell.dStar.val) := by
    rw [hsn] at hsize
    exact (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ Real.sqrt 2*I*2)).trans_eq (by ring)
  have hspec := physicalVacuumFirstChange_nativeFast_spectralMass_le G S O hO H a I E hH ha hI hE.le
    hshape hInv hDeriv hD hJ hsize'
  refine hspec.trans ?_
  change K₀ * O.shell.dStar.val ≤ reserve
  rw [hO.1]
  exact (mul_comm _ _).le.trans ((le_div_iff₀ hK₀).mp (hscale.trans (min_le_right _ _)))

end TiltedIsing.Impl.RG.Packet3

