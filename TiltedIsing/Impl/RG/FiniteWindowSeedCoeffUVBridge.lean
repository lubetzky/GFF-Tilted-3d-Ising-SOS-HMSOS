-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.FiniteWindowViaUVAtProducer
public import TiltedIsing.Impl.RG.UVSupportedProfileGerms
public import TiltedIsing.Impl.RG.UVPhysicalTaylor
public import TiltedIsing.Impl.Reference.C3SeedChiralKineticOrder
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
public import TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import all TiltedIsing.Impl.Reference.C3WardUVKineticOrder
public import TiltedIsing.Impl.Reference.C3WardUVKineticMesh
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBasedLogLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformWeightLimit
import all TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import Mathlib.Tactic

public section
open Classical Filter MeasureTheory
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

private theorem probe_field (c B : ℝ) (a : Bool × Bool) (x : ℝ × ℝ) :
    field c B a x = (if a.2 then (-1 : ℂ) else 1) •
      ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c B B 1 a x) := by
  let w : ℤˣ := if a.1 then 1 else -1
  have hw (u : ℤˣ) : decide (u = 1) = a.1 ↔ u = w := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> cases ha : a.1 <;> simp [w, ha]
  have hp (n : ℤ × ℤ) :
      referenceDensityTorusRawFourierPhase B n (if a.2 then x else -x) =
        (if a.2 then -Complex.I else Complex.I) * (dot (adaptedMode B n) x : ℂ) := by
    have he : referenceDensityShellMomentum B n = adaptedMode B n := rfl
    cases ha : a.2 <;> simp [referenceDensityTorusRawFourierPhase, he, dot]; ring
  unfold field packet7C3RetainedPositionProbe
  rw [← Finset.sum_attach, Fintype.sum_prod_type]
  simp only [hw, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    map_sum, Finset.smul_sum]
  change (∑ n : ↥(irModes c B), _) = _
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [hp, phiMode, dite_eq_left n.property, phi, gen, map_smul, smul_smul, inv_one, w]
  cases ha : a.2 <;> simp [inv_pow]

private theorem probe_pair {c B : ℝ} (hB : 0 < B) (n : ℤ × ℤ) (hn : n ∈ irModes c B)
    (β : Fin 2 → Bool × Bool) (x : Pos 2 0) (p : ℝ × ℝ) :
    let a := irEquiv c B (⟨n, hn⟩, 1)
    let q := adaptedMode B n
    let d := x (.inl 1) - x (.inl 0)
    (B^4 : ℝ) • (basis _).repr
      ((List.ofFn fun i => field c B (β i) (x (.inl i) + p)).prod)
        {phiIdx a false, phiIdx a true} =
      if β 0 = (true,true) ∧ β 1 = (true,false) then twoPointFourierPhase q d
      else if β 0 = (true,false) ∧ β 1 = (true,true) then -twoPointFourierPhase (-q) d
      else 0 := by
  intro a q d
  have h := packet7C3RetainedPositionProbe_quadratic_chiral c B B hB 1 n hn 1
    (β 0) (β 1) (x (.inl 0) + p) (x (.inl 1) + p)
  simp only [inv_one, one_pow, one_mul, add_sub_add_right_eq_sub, decide_true] at h
  rw [wardPhase_neg (adaptedMode B n) (x (.inl 0)) (x (.inl 1))] at h
  rw [← Module.Basis.coord_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one, probe_field, smul_mul_assoc, mul_smul_comm,
    map_smul, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  dsimp only [q, d, a]
  split_ifs at h with h₁ h₂
  · rw [ite_eq_left h₁]
    simpa [h₁.1, h₁.2, neg_mul, mul_neg] using h
  · rw [ite_eq_right h₁, ite_eq_left h₂]
    simpa [h₂.1, h₂.2, neg_mul, mul_neg] using h
  · rw [ite_eq_right h₁, ite_eq_right h₂]
    have hnz := Complex.ofReal_ne_zero.mpr hB.ne'
    rw [(mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (pow_ne_zero 4 hnz))]
    simp

theorem seedCoeff_pair_of_finite (w : Window) {B : ℝ} (hB : 0 < B)
    (r : ℕ) (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) B)
    (hμ : ∀ β : Fin 2 → Bool × Bool,
      IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation) :
    let a := irEquiv (packet7InitialRadius w.D) B (⟨n, hn⟩, 1)
    (B : ℂ)^2 * seedCoeff w B r {phiIdx a false, phiIdx a true} =
      ∑ β : Fin 2 → Bool × Bool, packet7C3UVQuadraticTest (adaptedMode B n) β
        (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane := by
  intro a
  let S := ({phiIdx a false, phiIdx a true} : Finset _)
  have hc : S.card = 2 := Finset.card_pair (phiIdx_false_lt_true a).ne
  let I := Set.Ioc (-(B/2)) (B/2)
  let c := packet7InitialRadius w.D
  have expand (U : Finset (Fin (4 * irDim c B))) {f : ℕ} (h : U.card = f) (hf : 0 < f) :
      seedCoeff w B r U = ∑ β : Fin f → Bool × Bool, ∫ y in I, ∫ z in I, ∫ᵛ x,
        (basis _).repr ((List.ofFn fun i => field c B (β i) (x (.inl i) + (y,z))).prod) U
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl ⟨0,hf⟩)).plane] := by
    subst f
    unfold seedCoeff
    rw [dite_eq_left hf]
  rw [expand S hc (by decide), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane
  letI : IsFiniteMeasure μ.variation := hμ β
  let D (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
  let A := ContinuousLinearMap.mul ℝ ℂ
  let F (p : ℝ × ℝ) (x : Pos 2 0) := (basis _).repr
    ((List.ofFn fun i => field c B (β i) (x (.inl i) + p)).prod) S
  have ht (q : ℝ × ℝ) : (∫ᵛ x, twoPointFourierPhase q (D x) ∂[A; μ]) =
      twoPointFourier (μ.map D) q := by
    have hd : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hp : Continuous (twoPointFourierPhase q) := by unfold twoPointFourierPhase dot; fun_prop
    exact (VectorMeasure.integral_map (B := A) (μ := μ) (f := twoPointFourierPhase q)
      hd hp.aestronglyMeasurable
      (Integrable.of_bound (hp.measurable.comp hd).aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]))).symm
  let t := packet7C3UVQuadraticTest (adaptedMode B n) β μ
  have he (p : ℝ × ℝ) : (∫ᵛ x, F p x ∂[A; μ]) = (B^4)⁻¹ • t := by
    rw [eq_inv_smul_iff₀ (pow_ne_zero 4 hB.ne')]
    rw [← VectorMeasure.integral_fun_smul]
    simp only [F, S, a, c, probe_pair hB n hn, t, packet7C3UVQuadraticTest]
    split_ifs
    · exact ht _
    · rw [VectorMeasure.integral_fun_neg]
      exact congrArg Neg.neg (ht _)
    · exact VectorMeasure.integral_zero
  change (B : ℂ)^2 * (∫ y in I, ∫ z in I, ∫ᵛ x, F (y,z) x ∂[A; μ]) = t
  have hI : volume.real I = B := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  simp only [he, setIntegral_const, hI, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  have hb := Complex.ofReal_ne_zero.mpr hB.ne'
  field_simp

theorem wardOrder_eq_taylor_of_nonempty (D : AdaptedInfraredCutoffData) {L : ℝ}
    (hL : 0 < L) (N : ℤ) (hN : packet7InitialRadius D ≤ gmt20NativeUVRadius N)
    (r : ℕ) {S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hS : S.Nonempty) :
    let c := packet7InitialRadius D
    let raw (g : ℂ) (t : Fin 0 → ℂ) := coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian
        g Fin.elim0 L N t))
    packet7C3WardUVOrder D 1 L N r Fin.elim0 Fin.elim0 S = taylorV2 r raw := by
  intro c raw
  rw [show taylorV2 r raw = _ from
    packet9UV_physicalTaylor_eq_nativeCumulant (m := 0) D hL N hN Fin.elim0 r hS]
  unfold packet7C3WardUVOrder
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, AlgHom.comp_apply]
  have e {X : Type} (v : X) (u : Fin 0 → X) (i : Fin (r+0)) :
      Fin.addCases (fun _ : Fin r => v) u i = v := by
    refine Fin.addCases ?_ (fun j => Fin.elim0 j) i
    intro j
    rw [Fin.addCases_left]
  have hi (i : Fin (0+r)) : i.val < r := by omega
  simp only [e, hi, dite_true]
  let P := packet7C3Parameters D
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  let V := splitAlg (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N))
  exact congrArg (fun d : ℕ => (r.factorial : ℂ)⁻¹ * (basis _).coord S
    (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
      (phiEmbed (gaussianCovarianceJointCumulant C (fun _ : Fin d => V))))) (Nat.zero_add r).symm

theorem wardOrder_tendsto_of_side (D : AdaptedInfraredCutoffData) {L : ℝ}
    (hL : 0 < L) (hT : 1 ≤ packet7InitialRadius D / 2 * L)
    (ε : ℝ) (hε : 0 < ε) (hs : Real.sqrt 1000 * ε ≤ 1/64)
    (r : ℕ) {S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hS : S.Nonempty) :
    ∃ z : ℂ, Tendsto (fun M : ℕ => packet7C3WardUVOrder D 1 L M r Fin.elim0 Fin.elim0 S)
      atTop (𝓝 z) := by
  obtain ⟨R, hR, _, _, H⟩ := packet9UV_physicalCommonBall_planeWaves
    (m := 0) D hL hT ε hε hs Fin.elim0 Fin.elim0
  obtain ⟨_, _, ht⟩ := H S hS
  let J := fun i : Fin 0 => packet8UVPlaneWave L (Fin.elim0 i) (packet8UVTransfer D L (Fin.elim0 i))
  have hJ : J = (Fin.elim0 : Fourier 0) := by funext i; exact Fin.elim0 i
  refine ⟨_, ((ht r).comp (tendsto_natCast_atTop_atTop (R := ℤ))).congr' ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
    (packet7InitialRadius D)] with M hM
  have hN : packet7InitialRadius D ≤ gmt20NativeUVRadius (M : ℤ) := by
    rw [gmt20NativeUVRadius, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    exact hM.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
  rw [wardOrder_eq_taylor_of_nonempty D hL M hN r hS]
  rw [← hJ]
  rfl

/-- The pinned cutoff side condition forces the physical window period to be at least one,
which is the guard used by the ordered wrapped-projection theorem. -/
theorem finiteWindow_period_ge_one_of_cutoffSide (w : Window)
    (hside : 1 ≤ (packet7InitialRadius w.D / 2) * w.L) : 1 ≤ w.L := by
  let P := packet7C3Parameters w.D
  have hs : packet7InitialRadius w.D / 2 ≤ 1 := by
    have hroot : Real.sqrt (referenceLatticeOrientedMatrix w.D).det = P.sqrtDisc := by
      rw [← packet7C3_discriminant_eq w.D, ← P.sqrtDisc_sq]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos P.sqrtDisc_pos]
    have hscale : packet7InitialRadius w.D / 2 = w.D.shell.dStar.val / P.sqrtDisc := by
      rw [packet7InitialRadius, hroot]
      field_simp [P.sqrtDisc_pos.ne']
    rw [hscale]
    exact (div_le_one₀ P.sqrtDisc_pos).2
      (Packet7R1.dStar_le_packet7C3_sqrtDisc w.D)
  have hm : (packet7InitialRadius w.D / 2) * w.L ≤ w.L := by
    calc
      _ ≤ 1 * w.L := mul_le_mul_of_nonneg_right hs w.pos.le
      _ = w.L := one_mul _
  exact hside.trans hm

theorem seedCoeff_eq_taylor_of_pinned (w : Window) {r : ℕ} (hr : 0 < r)
    (k : ℤ) (hs : 0 < packet7InitialRadius w.D / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    [Fact (0 < (packet7InitialRadius w.D / 2)*w.L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hcut : (w.M : ℤ) = (M : ℤ)+k+1)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top M n)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) w.L)
    (hside : 1 ≤ (packet7InitialRadius w.D / 2)*w.L)
    (hμ : ∀ β : Fin 2 → Bool × Bool,
      IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let s := c/2
    let T := s*w.L
    let a := irEquiv c w.L (⟨n,hn⟩, 1)
    let S := ({phiIdx a false, phiIdx a true} : Finset _)
    (∀ β : Fin 2 → Bool × Bool, packet7C3UVQuadraticTest (adaptedMode w.L n) β
      (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane =
      -((1 / (P.discriminant : ℂ))^r * ((s : ℂ) * (P.sqrtDisc : ℂ))) *
        packet7C3UVQuadraticTest (adaptedMode T n) β
          (nativeUVC3TopCoefficient T s (mul_pos hs w.pos) hs top 0 M r Fin.elim0 β (.inl 0))) →
    seedCoeff w w.L r S = taylorV2 r (fun g (t : Fin 0 → ℂ) =>
      coordV2 S (gmt20NativeRestrictModes c c w.L
        (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g Fin.elim0 w.L w.M t))) := by
  intro c P s T a S hp
  have hS : S.Nonempty := ⟨phiIdx a false, Finset.mem_insert_self ..⟩
  rw [← wardOrder_eq_taylor_of_nonempty w.D w.pos w.M hN r hS, hcut]
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr w.pos.ne'))
  have H := seedCoeff_pair_of_finite w w.pos r n hn hμ
  try dsimp only at H
  simp_rw [hp] at H
  rw [← Finset.mul_sum, neg_mul] at H
  have e := packet7C3WardUVOrder_twoPoint_eq_pinned hr w.D 1 w.L w.pos k hs hk top M hM htop n hn hside
  try dsimp only at e
  rw [neg_mul] at e
  exact H.trans (neg_eq_iff_eq_neg.mpr e.symm)

theorem zAt_tendsto_of_mesh (D : AdaptedInfraredCutoffData) (g L : ℝ) (h : 0 < L)
    (j : ℕ) (μ : ℕ → VectorMeasure (ℝ × ℝ) ℂ) (ν : VectorMeasure (ℝ × ℝ) ℂ)
    [IsFiniteMeasure ν.variation]
    (hν : Integrable (fun x : ℝ × ℝ => ‖x‖^2) ν.variation)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ᶠ M in atTop, IsFiniteMeasure (μ M).variation ∧
      Integrable (fun x : ℝ × ℝ => ‖x‖^2) (μ M).variation ∧
      (∫ x, ‖x‖^2 ∂(μ M).variation) + (∫ x, ‖x‖^2 ∂ν.variation) ≤ K)
    (ht : Tendsto (fun M => VectorMeasure.etvDist (μ M) ν) atTop (𝓝 0))
    (hm : ∀ᶠ M in atTop, Tendsto (fun B =>
      ((finiteLocalValues (packet7InitialRadius D) B
        (ordinary ⟨D,L,h,M⟩ g j B)).grad 1).2 - twoPointFourierMeshTwo B (μ M))
      atTop (𝓝 0)) :
    Tendsto (fun M => zAt ⟨D,L,h,M⟩ g j) atTop
      (𝓝 (-twoPointFourierFirstMomentTwo ν / ((packet7C3Parameters D).sqrtDisc : ℂ))) := by
  have ht' := twoPointFourierFirstMomentTwo_tendsto_of_etvDist μ ν hν hK hb ht
  refine (ht'.neg.div_const _).congr' ?_
  filter_upwards [hb, hm] with M hM hMesh
  letI := hM.1
  have H := hMesh.add (twoPointFourierMeshTwo_tendsto_firstMoment (μ M) hM.2.1)
  simp only [sub_add_cancel, zero_add] at H
  unfold zAt localAt scalarRatio limitLocalValues
  simp only [H.limUnder_eq]

theorem ratio_outer_of_mesh (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (d : ℝ → ℂ) (p : ℂ)
    (hn : Tendsto (fun L => ((finiteLocalValues (packet7InitialRadius D) L
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g j L)).grad 1).2) atTop (𝓝 p))
    (hd : Tendsto d atTop (𝓝 p)) :
    Tendsto (fun L => -d L / ((packet7C3Parameters D).sqrtDisc : ℂ))
      atTop (𝓝 (nativeStepRatio D g j)) := by
  unfold nativeStepRatio scalarRatio limitLocalValues
  simp only [hn.limUnder_eq]
  exact hd.neg.div_const _

/-- The UV ratio readout is reduced to a fixed-period signed-measure limit and its outer
first-moment comparison with the native scalar jet. -/
theorem packet9FiniteWindowRatioReadout_of_mesh
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (μ : ℝ → ℕ → VectorMeasure (ℝ × ℝ) ℂ)
    (ν : ℝ → VectorMeasure (ℝ × ℝ) ℂ) (K : ℝ → ℝ) (p : ℂ)
    (hνFinite : ∀ L, 8 ≤ packet9TorusSize D L (j+1) → IsFiniteMeasure (ν L).variation)
    (hνMoment : ∀ L, 8 ≤ packet9TorusSize D L (j+1) →
      Integrable (fun x : ℝ × ℝ => ‖x‖^2) (ν L).variation)
    (hK : ∀ L, 8 ≤ packet9TorusSize D L (j+1) → 0 ≤ K L)
    (hBound : ∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
      ∀ᶠ M in atTop, IsFiniteMeasure (μ L M).variation ∧
        Integrable (fun x : ℝ × ℝ => ‖x‖^2) (μ L M).variation ∧
        (∫ x, ‖x‖^2 ∂(μ L M).variation) + (∫ x, ‖x‖^2 ∂(ν L).variation) ≤ K L)
    (hDistance : ∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
      Tendsto (fun M => VectorMeasure.etvDist (μ L M) (ν L)) atTop (𝓝 0))
    (hMesh : ∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
      ∀ᶠ M in atTop, Tendsto (fun B =>
        ((finiteLocalValues (packet7InitialRadius D) B
          (ordinary ⟨D,L,h,M⟩ g j B)).grad 1).2 - twoPointFourierMeshTwo B (μ L M))
        atTop (𝓝 0))
    (hNative : Tendsto (fun L => ((finiteLocalValues (packet7InitialRadius D) L
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g j L)).grad 1).2) atTop (𝓝 p))
    (hOuterMoment : Tendsto (fun L => twoPointFourierFirstMomentTwo (ν L)) atTop (𝓝 p)) :
    ∃ Z : ℝ → ℂ,
      (∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
        Tendsto (fun M => zAt ⟨D,L,h,M⟩ g j) atTop (𝓝 (Z L))) ∧
      Tendsto Z atTop (𝓝 (nativeStepRatio D (g : ℂ) j)) := by
  let Z : ℝ → ℂ := fun L => -twoPointFourierFirstMomentTwo (ν L) /
    ((packet7C3Parameters D).sqrtDisc : ℂ)
  refine ⟨Z, ?_, ?_⟩
  · intro L h hsize
    letI : IsFiniteMeasure (ν L).variation := hνFinite L hsize
    exact zAt_tendsto_of_mesh D g L h j (μ L) (ν L) (hνMoment L hsize)
      (hK L hsize) (hBound L h hsize) (hDistance L h hsize) (hMesh L h hsize)
  · simpa [Z] using ratio_outer_of_mesh D g j
      (fun L => twoPointFourierFirstMomentTwo (ν L)) p hNative hOuterMoment

abbrev UVCoords (c L : ℝ) := Finset (Fin (4 * irDim c L)) → ℂ

@[expose] noncomputable def shellMap (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    (x : ((Fin (j+1) → ℂ) × UVCoords c L) × UVCoords c L) : ℂ :=
  let z (k : ℕ) := x.1.1 ⟨min k j, by omega⟩
  let U k := gmt20NativeShellInput P c L (z k)
  let Y k V := integrate (P.shellCovariance c L k (z k)) (U k V)
  let V (a : UVCoords c L) := Nat.rec (motive := fun _ => Alg (irDim c L))
    (∑ S, a S • basis _ S) (fun k v => logNormalized (Y k v)) j
  Complex.log (scalarPart (Y j (V x.2)) / scalarPart (Y j (V x.1.2))) -
    scalarPart (U j (V x.2))

private theorem shellMap_apply (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    (z : ℕ → ℂ) (V V₀ : ℕ → Alg (irDim c L))
    (H : ∀ k < j, ∀ A ∈ ({V,V₀} : Finset (ℕ → Alg (irDim c L))),
      A (k+1) = logNormalized (integrate (P.shellCovariance c L k (z k))
        (gmt20NativeShellInput P c L (z k) (A k)))) :
    let Y (A : ℕ → Alg (irDim c L)) := integrate (P.shellCovariance c L j (z j))
      (gmt20NativeShellInput P c L (z j) (A j))
    shellMap P c L j ((fun k => z k, fun S => (basis _).coord S (V₀ 0)),
      fun S => (basis _).coord S (V 0)) =
      Complex.log (scalarPart (Y V) / scalarPart (Y V₀)) -
        scalarPart (gmt20NativeShellInput P c L (z j) (V j)) := by
  let Y k v := integrate (P.shellCovariance c L k (z (min k j)))
    (gmt20NativeShellInput P c L (z (min k j)) v)
  have e (A) (hA : A ∈ ({V,V₀} : Finset (ℕ → Alg (irDim c L)))) (k : ℕ) (hk : k ≤ j) :
      Nat.rec (motive := fun _ => Alg (irDim c L))
        (∑ S, (basis _).coord S (A 0) • basis _ S)
        (fun i v => logNormalized (Y i v)) k = A k := by
    induction k with
    | zero => exact (basis _).sum_repr _
    | succ k ih =>
      simp only [ih (by omega), H k hk A hA]
      simp only [Y, min_eq_left (show k ≤ j by omega)]
  intro R
  unfold shellMap
  dsimp only
  rw [e V (by simp) j le_rfl, e V₀ (by simp) j le_rfl, min_self]

private theorem shellMap_signed (P : GMT20Parameters) (c g L : ℝ) {m : ℕ}
    (F : Fourier m) (z : ℕ → ℂ) (j : ℕ) :
    let u t : UVCoords c L := fun S => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)
    (fun t => shellMap P c L j ((fun k => z k, u 0), u t)) =
      gmt20SignedShellScalar P packet7C3UVProfile c packet7Gaussian g z F j L := by
  intro u
  funext t
  let A k := gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F k L
  have e := shellMap_apply P c L j z (fun k => A k t) (fun k => A k 0) (by
    intro k _ X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> simp only [A, gmt20SignedPotential, integrate])
  simp only [A, gmt20SignedPotential] at e
  exact e

private theorem mixedDerivative_param_of_jets
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    {m : ℕ} (aM : ℕ → E) (a : E) (uM : ℕ → (Fin m → ℂ) → U) (u : (Fin m → ℂ) → U)
    (G : E × U → ℂ) (hval : Tendsto aM atTop (𝓝 a))
    (haM : ∀ᶠ M in atTop, AnalyticAt ℂ (uM M) 0) (ha : AnalyticAt ℂ u 0)
    (h0 : Tendsto (fun M => uM M 0) atTop (𝓝 (u 0)))
    (hg : AnalyticAt ℂ G (a, u 0)) :
    let v (i : Fin m) := Pi.single i (1 : ℂ)
    (∀ (b : OrderedFinpartition m) (i : Fin b.length),
      Tendsto (fun M => iteratedFDeriv ℂ (b.partSize i) (uM M) 0 (v ∘ b.emb i))
        atTop (𝓝 (iteratedFDeriv ℂ (b.partSize i) u 0 (v ∘ b.emb i)))) →
    Tendsto (fun M => gmt20MixedDerivative (fun t => G (aM M, uM M t))) atTop
      (𝓝 (gmt20MixedDerivative (fun t => G (a, u t)))) := by
  intro v hj
  let fM M t := (aM M, uM M t)
  let f t := (a, u t)
  refine Packet3.allWord_iteratedFDeriv_comp_tendsto_of_subwords fM f G
    (haM.mono fun M H => analyticAt_const.prod H) (analyticAt_const.prod ha) hg
    (hval.prodMk_nhds h0) m v ?_
  intro b i
  have pair (a' : E) {V : (Fin m → ℂ) → U} (hU : AnalyticAt ℂ V 0) :
      iteratedFDeriv ℂ (b.partSize i) (fun t => (a', V t)) 0 (v ∘ b.emb i) =
        (0, iteratedFDeriv ℂ (b.partSize i) V 0 (v ∘ b.emb i)) := by
    have hc : ContDiffAt ℂ ⊤ (fun _ : Fin m → ℂ => a') 0 := contDiffAt_const
    have hd : ContDiffAt ℂ ⊤ V 0 := hU.contDiffAt
    rw [iteratedFDeriv_prodMk hc hd le_top,
      iteratedFDeriv_const_of_ne (b.partSize_pos i).ne']
    rfl
  unfold f
  rw [pair a ha]
  exact (tendsto_const_nhds.prodMk_nhds (hj b i)).congr'
    (haM.mono fun M hM => (pair (aM M) hM).symm)

theorem uvCoords_analytic_of_vacuum (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (hv : scalarPart (W w g F 0 0) ≠ 0) :
    AnalyticAt ℂ (fun t S => (basis _).coord S (logNormalized (W w g F 0 t))) 0 := by
  simp only [W] at hv ⊢
  exact AnalyticAt.pi (packet9FiniteWindowCoordsAnalyticLogNormalized
    (gmt20SignedUVWeight_algCoordsAnalytic (packet7C3Parameters w.D) packet7C3UVProfile
      (packet7InitialRadius w.D) packet7Gaussian g F w.L w.M) hv)

theorem uvCoords_analytic_of_supported (D : AdaptedInfraredCutoffData) {L : ℝ}
    (hL : 0 < L) (hT : 1 ≤ packet7InitialRadius D / 2 * L)
    (ε : ℝ) (hε : 0 < ε) (hs : Real.sqrt 1000 * ε ≤ 1/64)
    {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet9FourierSupportedIn r J) :
    ∃ R : ℝ, 0 < R ∧ ∀ (d : ℤˣ → ℂ) (g : ℂ), ‖g‖ < R →
      AnalyticAt ℂ (fun t S => (basis _).coord S (gmt20SignedUVPotential
        (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian g (packet9BareProfileFourier J d) L t)) 0 := by
  obtain ⟨R,hR,H⟩ := packet9UV_sourceGerms_of_fourierSupported D hL hT ε hε hs hJ
  exact ⟨R,hR,fun d g hg => AnalyticAt.pi (H d g hg).2⟩

private theorem shellMap_window (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ) :
    let c := packet7InitialRadius w.D
    let u t : UVCoords c w.L := fun S => (basis _).coord S (logNormalized (W w g F 0 t))
    (fun t => shellMap (packet7C3Parameters w.D) c w.L j
      ((fun k => zAt w g k, u 0), u t)) = shell w g F j := by
  intro c u
  funext t
  let A k s := logNormalized (W w g F k s)
  have e := shellMap_apply (packet7C3Parameters w.D) c w.L j (zAt w g)
      (fun k => A k t) (fun k => A k 0) (by
    intro k _ X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> simp only [A, W] <;> rfl)
  refine e.trans ?_
  simp only [shell, logRatio, W, A, step, c]

theorem shell_tendsto_of_uvJets (D : AdaptedInfraredCutoffData) (g L : ℝ) (h : 0 < L)
    (j : ℕ) {m : ℕ} (F : Fourier m) (z : ℕ → ℂ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let w (M : ℕ) : Window := ⟨D,L,h,M⟩
    let uM M t : UVCoords c L := fun S => (basis _).coord S (logNormalized (W (w M) g F 0 t))
    let u t : UVCoords c L := fun S => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)
    let v (i : Fin m) := Pi.single i (1 : ℂ)
    (∀ k ≤ j, Tendsto (fun M => zAt (w M) g k) atTop (𝓝 (z k))) →
    (∀ᶠ M in atTop, AnalyticAt ℂ (uM M) 0) → AnalyticAt ℂ u 0 →
    Tendsto (fun M => uM M 0) atTop (𝓝 (u 0)) →
    (∀ (b : OrderedFinpartition m) (i : Fin b.length),
      Tendsto (fun M => iteratedFDeriv ℂ (b.partSize i) (uM M) 0 (v ∘ b.emb i))
        atTop (𝓝 (iteratedFDeriv ℂ (b.partSize i) u 0 (v ∘ b.emb i)))) →
    AnalyticAt ℂ (shellMap P c L j) ((fun k => z k, u 0), u 0) →
    Tendsto (fun M => gmt20MixedDerivative (shell (w M) g F j)) atTop
      (𝓝 (gmt20MixedDerivative
        (gmt20SignedShellScalar P packet7C3UVProfile c packet7Gaussian g z F j L))) := by
  intro c P w uM u v hz haM ha h0 hj hg
  let E := (Fin (j+1) → ℂ) × UVCoords c L
  let aM (M : ℕ) : E := (fun k => zAt (w M) g k, uM M 0)
  let a : E := (fun k => z k, u 0)
  have hvec : Tendsto (fun M (k : Fin (j+1)) => zAt (w M) g k) atTop
      (𝓝 (fun k : Fin (j+1) => z k)) :=
    tendsto_pi_nhds.mpr fun k => hz k.val (Nat.le_of_lt_succ k.isLt)
  have hval : Tendsto aM atTop (𝓝 a) := hvec.prodMk_nhds h0
  have H := mixedDerivative_param_of_jets aM a uM u (shellMap P c L j) hval haM ha h0 hg hj
  rw [← shellMap_signed P c g L F z j]
  exact H.congr' (Eventually.of_forall fun M =>
    congrArg gmt20MixedDerivative (shellMap_window (w M) g F j))

/-- Fixed-period finite-window shell convergence follows from the ratio limits, UV coordinate
germs, and convergence of every source derivative used by the mixed readout. The remaining
derivative and shell-map analyticity inputs are displayed explicitly. -/
theorem packet9ShellReadout_tendsto_of_uvJets (D : AdaptedInfraredCutoffData) (g L : ℝ)
    (h : 0 < L) (j : ℕ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let w (M : ℕ) : Window := ⟨D,L,h,M⟩
    let uM M t : UVCoords c L := fun S => (basis _).coord S
      (logNormalized (W (w M) g F 0 t))
    let u t : UVCoords c L := fun S => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)
    let v (i : Fin m) := Pi.single i (1 : ℂ)
    (∀ k ≤ j, Tendsto (fun M => zAt (w M) g k) atTop
      (𝓝 (nativeStepRatio D (g : ℂ) k))) →
    (∀ᶠ M in atTop, AnalyticAt ℂ (uM M) 0) →
    AnalyticAt ℂ u 0 →
    Tendsto (fun M => uM M 0) atTop (𝓝 (u 0)) →
    (∀ (b : OrderedFinpartition m) (i : Fin b.length),
      Tendsto (fun M => iteratedFDeriv ℂ (b.partSize i) (uM M) 0 (v ∘ b.emb i))
        atTop (𝓝 (iteratedFDeriv ℂ (b.partSize i) u 0 (v ∘ b.emb i)))) →
    AnalyticAt ℂ (shellMap P c L j)
      ((fun k => nativeStepRatio D (g : ℂ) k, u 0), u 0) →
    Tendsto (fun M => gmt20MixedDerivative (shell (w M) g F j)) atTop
      (𝓝 (packet9ShellScalarAt D g J j L)) := by
  intro c P F w uM u v hRatio hFinite hUV hValue hJets hShellAnalytic
  have hRatio' (k : ℕ) (hk : k ≤ j) :
      Tendsto (fun M => zAt (w M) g k) atTop
        (𝓝 (gmt20NativeScalarRatios P packet7C3UVProfile c packet7Gaussian (g : ℂ) k)) := by
    simpa [nativeStepRatio, gmt20NativeScalarRatios, P, c, w] using hRatio k hk
  have h := shell_tendsto_of_uvJets D g L h j F
      (fun k => gmt20NativeScalarRatios P packet7C3UVProfile c packet7Gaussian (g : ℂ) k)
      hRatio' hFinite hUV hValue hJets hShellAnalytic
  change Tendsto (fun M => gmt20MixedDerivative (shell (w M) g F j)) atTop
    (𝓝 (gmt20MixedDerivative (gmt20SignedShellScalar (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ)
      (gmt20NativeScalarRatios (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ)) F j L)))
  exact h

/-- The two fixed-period UV readouts and the plane-shell limit assemble the comparison binder
required by the `:119` producer. The bounded-period analyticity clause remains explicit. -/
theorem packet9FiniteWindowViaUVAt_of_eventual_and_fixedShellReadouts
    (D : AdaptedInfraredCutoffData) (g₀ g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hg : |g| < g₀) (hm : 3 ≤ m)
    (hEventual : ∀ g : ℝ, |g| < g₀ → ∀ (m : ℕ)
      (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)), 3 ≤ m →
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0)
    (hBounded : ∀ (j : ℕ) (L₀ : ℝ),
      (∀ L, L₀ ≤ L → AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0) →
      ∀ L, L ≤ L₀ → 8 ≤ packet9TorusSize D L 0 →
        AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0)
    (hPlane : Packet9PlaneShellLimits D g J)
    (hZ : ∀ j : ℕ, ∀ L (h : 0 < L),
      8 ≤ packet9TorusSize D L (j+1) →
        Tendsto (fun M => zAt ⟨D,L,h,M⟩ g j) atTop
          (𝓝 (nativeStepRatio D (g : ℂ) j)))
    (hShell : ∀ j : ℕ, ∀ L (h : 0 < L),
      8 ≤ packet9TorusSize D L (j+1) →
        Tendsto (fun M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ g
          (packet9BareProfileFourier J (packet9InitialDensity D g)) j)) atTop
          (𝓝 (packet9ShellScalarAt D g J j L))) :
    Packet9FiniteWindowViaUVAt D g J := by
  apply packet9FiniteWindowViaUVAt_of_eventual_and_comparison D g₀ g J hg hm
    hEventual hBounded
  intro j
  let Z : ℝ → ℂ := fun _ => nativeStepRatio D (g : ℂ) j
  let S : ℝ → ℂ := packet9ShellScalarAt D g J j
  let p : ℂ := packet9PlaneShell D g J j
  refine ⟨Z, S, p, ?_, ?_, ?_, ?_⟩
  · intro L h hsize
    exact ⟨by simpa [Z] using hZ j L h hsize,
      by simpa [S] using hShell j L h hsize⟩
  · simpa [Z] using (tendsto_const_nhds : Tendsto Z atTop (𝓝 (nativeStepRatio D (g : ℂ) j)))
  · simpa [S, p] using hPlane j
  · simpa [S] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
