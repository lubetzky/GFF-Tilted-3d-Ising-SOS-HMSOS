-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSelectedDisc
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalFamilyWaves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPhysicalInsertion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalWaveMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalBareMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionPowerMass
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # Selected-line mass of the section-dressed principal covariance on the circle -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Matrix Transfer Weak51
open scoped ENNReal

local notation "Pt" => ℤ × ℤ
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem sectionLine_sum_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → κ) (he : Function.Injective e) (F : κ → ℝ) (hF : ∀ k, 0 ≤ F k) :
    (∑ i, F (e i)) ≤ ∑ k, F k := by
  classical
  rw [← Finset.sum_image (f := F) (fun a _ b _ h => he h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hF k

private theorem sectionLine_scaled_mass {e : Pt → ℂ} {a M : ℝ} (c : ℂ)
    (hs : Summable fun z => firstIntegrationSpatialWeight a z * ‖e z‖)
    (hM : (∑' z, firstIntegrationSpatialWeight a z * ‖e z‖) ≤ M) :
    Summable (fun z => firstIntegrationSpatialWeight a z * ‖c * e z‖) ∧
      (∑' z, firstIntegrationSpatialWeight a z * ‖c * e z‖) ≤ ‖c‖ * M := by
  have h (z : Pt) : firstIntegrationSpatialWeight a z * ‖c * e z‖ =
      ‖c‖ * (firstIntegrationSpatialWeight a z * ‖e z‖) := by
    rw [norm_mul]
    ring
  simp only [h]
  exact ⟨hs.mul_left _, by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hM (norm_nonneg _)⟩

private theorem sectionLine_matrix_sum {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) (W : Matrix (Fin m) (Fin n) ℂ) (a b : Fin n) :
    (∑ d, ∑ f, B a d * X d f * W f b) = (B * X * W) a b := by
  simp only [Matrix.mul_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- On the circle of radius `R`, the principal covariance polynomial
matrix has a selected-support line mass bounded in terms of the family
envelopes alone: the bare row mass, the two oriented external waves, the
shell covariance and the compensator insertion. The bound is uniform in
the section, in the jet order and in the circle point. -/
theorem uvPrincipalSectionSelectedLine_le_of_familyEnvelope
    {T : RGTorusShape} (y : Fin 3 → ℂ) (o : X[T] → HexCoord)
    (ho : ∀ u, (o u : X[T]) = u)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (hκ : 2*a ≤ κ*Real.sqrt P.s0.val)
    {ι : Type*} {Cf : FirstStepFamilyConstants} (K : FirstStepFamilyData ι Cf)
    (member : ι) (haExt : a ≤ Cf.externalExponent) (haRow : a ≤ Cf.rowExponent)
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (s : Fin d → Pt) (hsInj : Function.Injective s) (loc : HexVertex → Fin d)
    (hs : ∀ q : X[T], ∀ c : Bool,
      s (loc (o q, c)) = torusFirstStepModeCoordinates (o q))
    (t : ℂ) (R : ℝ) (hR : 0 ≤ R) (ht : ‖t‖ ≤ R) (N : ℕ)
    (hsmall : R * (6 * Fintype.card JetLeg * Ci * ‖P.y‖) < 1) :
    let fast : Matrix (Fin d) (Fin d) ℂ := fun i j =>
      K.covariance.kernel member (s i-s j)
    let B : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
        (fun i v => (Real.sqrt Cf.scale : ℂ) *
          K.externalKernel member (s i-v.val)) i j
    let W : Matrix (Fin m) (Fin d) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
        (fun k v => (Real.sqrt Cf.scale : ℂ)⁻¹ *
          K.externalKernel member (v.val-s k)) j i
    let C₀ := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let Mc := vacuumPlanarSpatial_windowCompensator P V ix
    let coeff r : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j =>
      (if r = 0 then fast i j else 0) +
        ∑ u, ∑ f, B i u * (C₀ * (-(Mc.transpose*C₀))^r) u f * W f j
    let CP : Matrix (Fin (Fintype.card X[T]))
        (Fin (Fintype.card X[T])) (Polynomial ℂ) := Matrix.of fun i j =>
      uvCompensatorJet N fun r =>
        physicalT3MatchedSiteCovariance y o loc (coeff r) i j
    ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' v, vacuumTorusSelectedSupportLine T a
        (Matrix.of fun i j => (CP i j).eval t) root v) ≤
        ENNReal.ofReal (4 * (Cf.rowMass +
          (Fintype.card JetLeg * (Real.sqrt Cf.scale * Cf.externalMass)) *
          (Fintype.card JetLeg * (Ci / P.s0.val)) *
          (Fintype.card JetLeg * ((Real.sqrt Cf.scale)⁻¹ * Cf.externalMass)) *
          (1 - R * (6 * Fintype.card JetLeg * Ci * ‖P.y‖))⁻¹)) := by
  classical
  intro fast B W C₀ Mc coeff CP root
  have hs0 : 0 < P.s0.val := P.s0.property
  have hsc : 0 < Real.sqrt Cf.scale := Real.sqrt_pos.mpr Cf.scale_pos
  have hcard : 1 ≤ (Fintype.card JetLeg : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨((0 : Fin 4), JetMultiIndex.zero)⟩
  have hCi : 0 ≤ Ci := H.line_pos.le
  have hExt : 0 ≤ Cf.externalMass := Cf.externalMass_pos.le
  -- positions and injectivity of the vertex maps
  let pos (i : Fin m) : Pt := (ix i).2.val
  let x (u : X[T]) : Pt := torusFirstStepModeCoordinates (o u)
  let left (u : X[T]) : Fin d := loc (whiteVertex (o u))
  let right (u : X[T]) : Fin d := loc (blackVertex (o u))
  have hleftS (u : X[T]) : s (left u) = x u := by
    simpa only [left, x, whiteVertex] using hs u false
  have hrightS (u : X[T]) : s (right u) = x u := by
    simpa only [right, x, blackVertex] using hs u true
  have hxInj : Function.Injective x := by
    intro u v h
    have ho' : o u = o v := torusFirstStepModeCoordinates.injective h
    rw [← ho u, ← ho v, ho']
  have hleftInj : Function.Injective left := fun u v h =>
    hxInj (by rw [← hleftS u, ← hleftS v, h])
  have hrightInj : Function.Injective right := fun u v h =>
    hxInj (by rw [← hrightS u, ← hrightS v, h])
  -- the jet rescaling
  let dd (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
  have hd : ∀ i, dd i ≠ 0 := fun i =>
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs0.ne')
  let Dm : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal dd
  let Dm' : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i => (dd i)⁻¹)
  obtain ⟨hMat1, hMat2⟩ := uvPrincipalSectionMatrices_eq_rescaled P O ix
  let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
  let Cpair : Matrix (Fin m) (Fin m) ℂ := fun i j =>
    jetKernelOneStepJetPairing P.s0.val g.value ((ix i).1, (ix i).2.val)
      ((ix j).1, (ix j).2.val)
  have hCn : Dm' * C₀ * Dm' = Cpair := hMat1
  have hJn : Dm * Mc.transpose * Dm = (Dm * Mc * Dm).transpose := hMat2
  have hBD : B * Dm = B :=
    (uvPrincipalSectionLift_mul_jetScale ix O.shell.p 0
      (fun i v => (Real.sqrt Cf.scale : ℂ) * K.externalKernel member (s i-v.val))
      (P.s0.val : ℂ)).1
  have hDW : Dm * W = W :=
    (uvPrincipalSectionLift_mul_jetScale ix O.shell.p 1
      (fun k v => (Real.sqrt Cf.scale : ℂ)⁻¹ * K.externalKernel member (v.val-s k))
      (P.s0.val : ℂ)).2
  have hres (r : ℕ) : B * (C₀ * (-(Mc.transpose * C₀))^r) * W =
      B * (Cpair * (-((Dm * Mc * Dm).transpose * Cpair))^r) * W := by
    have h : B * (C₀ * (-(Mc.transpose * C₀))^r) * W =
        (B * Dm) * ((Dm' * C₀ * Dm') *
          (-((Dm * Mc.transpose * Dm) * (Dm' * C₀ * Dm')))^r) * (Dm * W) :=
      uvPrincipalSectionPower_eq_rescaled dd hd B C₀ Mc.transpose W r
    rw [h, hCn, hJn, hBD, hDW]
  -- the factor masses
  obtain ⟨hCr, hCc⟩ := uvPrincipalSectionShell_mass_le_of_control O H ha hκ ix
  obtain ⟨hNr, hNc⟩ := uvPrincipalSectionInsertion_weightedMass_of_control P O H ha hκ ix
  obtain ⟨hFr, hFc⟩ := uvPrincipalBareFast_mass_le_of_familyEnvelope K member o ho haRow
  obtain ⟨hExtS, hExtM⟩ := uvPrincipalFamilyExternalKernel_mass_of_exponent K member haExt
  obtain ⟨hExtNS, hExtNM⟩ := uvPrincipalFamilyExternalKernel_neg_mass_of_exponent K member haExt
  have hsqNorm : ‖(Real.sqrt Cf.scale : ℂ)‖ = Real.sqrt Cf.scale := by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg hsc.le
  have hsqInvNorm : ‖(Real.sqrt Cf.scale : ℂ)⁻¹‖ = (Real.sqrt Cf.scale)⁻¹ := by
    rw [norm_inv, hsqNorm]
  obtain ⟨hBS, hBM⟩ := sectionLine_scaled_mass (Real.sqrt Cf.scale : ℂ) hExtS hExtM
  obtain ⟨hWS, hWM⟩ := sectionLine_scaled_mass ((Real.sqrt Cf.scale : ℂ)⁻¹) hExtNS hExtNM
  rw [hsqNorm] at hBM
  rw [hsqInvNorm] at hWM
  have hwaveB := uvPrincipalWave_mass_le_of_spatialMass ix O.shell.p 0 s hsInj
    (fun i v => (Real.sqrt Cf.scale : ℂ) * K.externalKernel member (s i-v.val))
    (fun z => (Real.sqrt Cf.scale : ℂ) * K.externalKernel member z)
    (fun i v => le_of_eq rfl) hBS hBM
  have hwaveW := uvPrincipalWave_mass_le_of_spatialMass ix O.shell.p 1 s hsInj
    (fun k v => (Real.sqrt Cf.scale : ℂ)⁻¹ * K.externalKernel member (v.val-s k))
    (fun z => (Real.sqrt Cf.scale : ℂ)⁻¹ * K.externalKernel member (-z))
    (fun k v => by rw [show v.val - s k = -(s k - v.val) by abel]) hWS hWM
  set b : ℝ := Fintype.card JetLeg * (Real.sqrt Cf.scale * Cf.externalMass) with hb
  set w : ℝ := Fintype.card JetLeg * ((Real.sqrt Cf.scale)⁻¹ * Cf.externalMass) with hw
  set gm : ℝ := Fintype.card JetLeg * (Ci / P.s0.val) with hgm
  set q : ℝ := 6 * Fintype.card JetLeg * Ci * ‖P.y‖ with hq
  have hb0 : 0 ≤ b := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hg0 : 0 ≤ gm := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hMB : Real.sqrt Cf.scale * Cf.externalMass ≤ b := by
    rw [hb]
    nlinarith [mul_nonneg hsc.le hExt]
  have hMW : (Real.sqrt Cf.scale)⁻¹ * Cf.externalMass ≤ w := by
    rw [hw]
    nlinarith [mul_nonneg (inv_nonneg.mpr hsc.le) hExt]
  -- the wave masses in the orientation of the selected-line theorem
  have hBrow (u : X[T]) :
      (∑ i, firstIntegrationSpatialWeight a (x u - pos i) * ‖B (left u) i‖) ≤ b := by
    have := hwaveB.1 (left u)
    rw [hleftS] at this
    exact this
  have hBcol (i : Fin m) :
      (∑ u, firstIntegrationSpatialWeight a (x u - pos i) * ‖B (left u) i‖) ≤ b := by
    have h1 := sectionLine_sum_comp_le left hleftInj
      (fun k => firstIntegrationSpatialWeight a (s k - pos i) * ‖B k i‖)
      (fun k => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    have h2 := hwaveB.2 i
    refine le_trans (le_of_eq ?_) (h1.trans (h2.trans hMB))
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hleftS]
  have hWrow (v : X[T]) :
      (∑ j, firstIntegrationSpatialWeight a (pos j - x v) * ‖W j (right v)‖) ≤ w := by
    have := hwaveW.1 (right v)
    rw [hrightS] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← firstIntegrationSpatialWeight_neg, neg_sub]
  have hWcol (j : Fin m) :
      (∑ v, firstIntegrationSpatialWeight a (pos j - x v) * ‖W j (right v)‖) ≤ w := by
    have h1 := sectionLine_sum_comp_le right hrightInj
      (fun k => firstIntegrationSpatialWeight a (s k - pos j) * ‖W j k‖)
      (fun k => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    have h2 := hwaveW.2 j
    refine le_trans (le_of_eq ?_) (h1.trans (h2.trans hMW))
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [hrightS]
    rw [← firstIntegrationSpatialWeight_neg, neg_sub]
  have hfast (u v : X[T]) :
      ‖fast (left u) (right v)‖ = ‖K.covariance.kernel member (x u - x v)‖ := by
    simp only [fast, hleftS, hrightS]
  have hfr (u : X[T]) :
      (∑ v, firstIntegrationSpatialWeight a (x u - x v) * ‖fast (left u) (right v)‖) ≤
        Cf.rowMass := by
    simp only [hfast]
    exact hFr u
  have hfc (v : X[T]) :
      (∑ u, firstIntegrationSpatialWeight a (x u - x v) * ‖fast (left u) (right v)‖) ≤
        Cf.rowMass := by
    simp only [hfast]
    exact hFc v
  have hmain := uvPrincipalCovarianceJet_support_le_of_factorMass y o ho loc pos fast B
    (fun j l => W l j) Cpair (Dm * Mc * Dm) ha Cf.rowMass_pos.le hb0 hg0 hq0 hw0 hR
    hsmall t ht N hfr hfc hBrow hBcol hCr hCc hNr hNc hWcol hWrow root
  have hcoeff (k : ℕ) : coeff k = Matrix.of fun i j =>
      (if k = 0 then fast i j else 0) +
        ∑ p, ∑ l, B i p * (Cpair * (-((Dm * Mc * Dm).transpose * Cpair))^k) p l * W l j := by
    ext i j
    simp only [coeff, Matrix.of_apply]
    congr 1
    rw [sectionLine_matrix_sum B (C₀ * _) W i j, sectionLine_matrix_sum B (Cpair * _) W i j,
      hres k]
  have hCP : (Matrix.of fun i j => (CP i j).eval t) = Matrix.of fun i j =>
      (uvCompensatorJet N (fun k => physicalT3MatchedSiteCovariance y o loc
        (Matrix.of fun i j => (if k = 0 then fast i j else 0) +
          ∑ p, ∑ l, B i p * (Cpair * (-((Dm * Mc * Dm).transpose * Cpair))^k) p l *
            W l j) i j)).eval t := by
    ext i j
    simp only [CP, Matrix.of_apply, hcoeff]
  rw [hCP]
  exact hmain

/-- The doubled selected-support line of the section-dressed principal
covariance at the circle point `t`, in the form consumed by the principal
quartet root profile: the line mass of `uvPrincipalSectionSelectedLine_le_of_familyEnvelope`
times `32 * exp 4`. -/
theorem uvPrincipalSelectedLine_envelope_le_of_sum_le
    {T : RGTorusShape} {a X : ℝ} (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (hX : 0 ≤ X)
    (h : (∑' y, vacuumTorusSelectedSupportLine T a C x y) ≤ ENNReal.ofReal (4 * X)) :
    (∑' y, ENNReal.ofReal (4 * Real.exp 4) *
      (2 * vacuumTorusSelectedSupportLine T a C x y)) ≤
        ENNReal.ofReal (32 * Real.exp 4 * X) := by
  simp only [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.exp 4)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
