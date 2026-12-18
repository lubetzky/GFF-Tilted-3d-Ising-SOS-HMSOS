-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
public import TiltedIsing.Impl.RG.JetKernelInitialMomentNorm
import Mathlib.Tactic

/-! # The fundamental-domain lift of a root-pinned quotient kernel

§5.7.3 [`sec:height-gaussianity`]; the setting of `lem:reference-density-gaussian`, whose proof works on a torus of side `L`. The trimming map acts on bulk
jet kernels, and the finite-volume consumers periodize bulk kernels
(`finiteVolumeBBFPhysicalInput_hasSum_at_pivot`). A root-pinned kernel on
the finite quotient `(ℤ × ℤ) ⧸ Γ` is lifted to a bulk kernel by placing each
non-root leg at a lift of its class of minimal sup norm, relative to the
root, and restoring covariance and the exterior projection with
`JetKernel.ofRelative`.

The planar diameter of the lifted positions is at most twice the
quotient diameter, so the initial moment norm of the lift (the input norm
of the initial trim, `JetKernel.trim_initialMomentNorm_le`) is
controlled by the quotient row norm `finiteVolumeJetRowNorm`, with the
spatial decay constant multiplied by `4` and the degree weight by `2`.
No property of the torus, of the reference model, or of the twist enters.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- The sup norm of an integer vector, as a natural number. -/
@[expose] def finiteVolumeIntNorm (x : ℤ × ℤ) : ℕ := max x.1.natAbs x.2.natAbs

/-- The planar norm of an integer displacement is its integer sup norm. -/
theorem norm_rgIntegerDisplacement_eq_intNorm (x : ℤ × ℤ) :
    ‖rgIntegerDisplacement x‖ = (finiteVolumeIntNorm x : ℝ) := by
  simp only [rgIntegerDisplacement, finiteVolumeIntNorm, Prod.norm_def, Real.norm_eq_abs,
    Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]

/-- A lift of a quotient class of minimal sup norm. -/
@[expose] noncomputable def finiteVolumeMinimalLift (Γ : AddSubgroup (ℤ × ℤ))
    (q : (ℤ × ℤ) ⧸ Γ) : ℤ × ℤ :=
  Function.argminOn finiteVolumeIntNorm {x : ℤ × ℤ | (x : (ℤ × ℤ) ⧸ Γ) = q}
    (QuotientAddGroup.mk_surjective q)

/-- The minimal lift lies in its class. -/
theorem finiteVolumeMinimalLift_mk (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) :
    ((finiteVolumeMinimalLift Γ q : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = q :=
  Function.argminOn_mem finiteVolumeIntNorm {x : ℤ × ℤ | (x : (ℤ × ℤ) ⧸ Γ) = q}
    (QuotientAddGroup.mk_surjective q)

/-- The minimal lift realizes the quotient jet distance. -/
theorem finiteVolumeMinimalLift_norm_le (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) :
    ‖rgIntegerDisplacement (finiteVolumeMinimalLift Γ q)‖ ≤ finiteVolumeJetDistance Γ q := by
  apply le_csInf
  · obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨_, x, hx, rfl⟩
  · rintro d ⟨x, hx, rfl⟩
    rw [norm_rgIntegerDisplacement_eq_intNorm, norm_rgIntegerDisplacement_eq_intNorm]
    have hmem : x ∈ {x : ℤ × ℤ | (x : (ℤ × ℤ) ⧸ Γ) = q} := hx
    exact_mod_cast not_lt.mp (Function.not_lt_argminOn finiteVolumeIntNorm _ hmem)

/-- The quotient distance of a non-root class from the root is at most
the quotient diameter of the root-pinned tuple. -/
theorem finiteVolumeJetDistance_le_diameter (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ}
    (q : Fin n → (ℤ × ℤ) ⧸ Γ) (i : Fin n) :
    finiteVolumeJetDistance Γ (q i) ≤
      finiteVolumeJetDiameter Γ (Fin.cons 0 q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) := by
  have h := Finset.le_sup (f := fun ij : Fin (n + 1) × Fin (n + 1) =>
    Real.toNNReal (finiteVolumeJetDistance Γ
      ((Fin.cons 0 q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) ij.1 -
        (Fin.cons 0 q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) ij.2)))
    (Finset.mem_univ (i.succ, 0))
  simp only [Fin.cons_succ, Fin.cons_zero, sub_zero] at h
  unfold finiteVolumeJetDiameter
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr h)

/-- The minimal lifts of a root-pinned quotient tuple have planar
diameter at most twice its quotient diameter. -/
theorem jetPositionDiameter_minimalLift_le (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ}
    (q : Fin n → (ℤ × ℤ) ⧸ Γ) :
    (jetPositionDiameter (Fin.cons 0 (fun i => finiteVolumeMinimalLift Γ (q i)) :
        Fin (n + 1) → ℤ × ℤ) : ℝ) ≤
      2 * finiteVolumeJetDiameter Γ (Fin.cons 0 q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) := by
  set m : Fin (n + 1) → ℤ × ℤ := Fin.cons 0 (fun i => finiteVolumeMinimalLift Γ (q i))
  set d := finiteVolumeJetDiameter Γ (Fin.cons 0 q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ)
  have hd0 : 0 ≤ d := NNReal.coe_nonneg _
  have hm (i : Fin (n + 1)) : ‖rgIntegerDisplacement (m i)‖ ≤ d := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [m, rgIntegerDisplacement] using hd0
    · simp only [m, Fin.cons_succ]
      exact (finiteVolumeMinimalLift_norm_le Γ (q j)).trans
        (finiteVolumeJetDistance_le_diameter Γ q j)
  have hsup : (Finset.univ.sup fun ij : Fin (n + 1) × Fin (n + 1) =>
      ‖rgIntegerDisplacement (m ij.1 - m ij.2)‖₊) ≤ (2 * d).toNNReal := by
    apply Finset.sup_le
    intro ij _
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
    have hsub : rgIntegerDisplacement (m ij.1 - m ij.2) =
        rgIntegerDisplacement (m ij.1) - rgIntegerDisplacement (m ij.2) := by
      ext <;> simp [rgIntegerDisplacement]
    rw [hsub]
    linarith [norm_sub_le (rgIntegerDisplacement (m ij.1)) (rgIntegerDisplacement (m ij.2)),
      hm ij.1, hm ij.2]
  unfold jetPositionDiameter
  calc _ ≤ ((2 * d).toNNReal : ℝ) := NNReal.coe_le_coe.mpr hsup
    _ = 2 * d := Real.coe_toNNReal _ (by positivity)

/-- The relative coefficients of the fundamental-domain lift: the
non-root legs sit at the minimal lifts of their classes, relative to the
root at `0`; every other relative tuple carries `0`. -/
@[expose] noncomputable def finiteVolumeBulkLiftRelative (Γ : AddSubgroup (ℤ × ℤ))
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ) :
    (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ
  | 0, _, _ => 0
  | n + 1, a, z =>
    if ∀ i : Fin (n + 1), z.val i.succ = finiteVolumeMinimalLift Γ (z.val i.succ : (ℤ × ℤ) ⧸ Γ)
    then K n a (fun i => (z.val i.succ : (ℤ × ℤ) ⧸ Γ)) else 0

/-- The bulk jet kernel of a root-pinned quotient kernel: the exterior
projection of the covariant restoration of its fundamental-domain lift. -/
@[expose] noncomputable def finiteVolumeBulkLift (p : Fin 2 → ℝ × ℝ)
    (Γ : AddSubgroup (ℤ × ℤ))
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ) :
    JetKernel p :=
  JetKernel.ofRelative p (finiteVolumeBulkLiftRelative Γ K)

/-- The anchored tuple of minimal lifts of a root-pinned quotient tuple. -/
@[expose] noncomputable def finiteVolumeMinimalLiftTuple (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ}
    (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) : RGAnchoredPositionTuple (n + 1) :=
  ⟨Fin.cons 0 (fun i => finiteVolumeMinimalLift Γ (q i)), rfl⟩

theorem finiteVolumeMinimalLiftTuple_injective (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ) :
    Function.Injective (finiteVolumeMinimalLiftTuple Γ (n := n)) := by
  intro q q' h
  funext i
  have hi := congrArg (fun z : RGAnchoredPositionTuple (n + 1) => z.val i.succ) h
  simp only [finiteVolumeMinimalLiftTuple, Fin.cons_succ] at hi
  rw [← finiteVolumeMinimalLift_mk Γ (q i), ← finiteVolumeMinimalLift_mk Γ (q' i), hi]

/-- The weighted relative mass of the lift is the quotient row sum, with
the spatial decay constant doubled. -/
theorem finiteVolumeBulkLiftRelative_mass_le (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (n : ℕ) :
    jetRelativeMass (finiteVolumeBulkLiftRelative Γ K) κ s (n + 1) ≤
      ∑' a : Fin (n + 2) → JetLeg, ENNReal.ofReal (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ,
        (s ^ jetWordOrder a * Real.exp ((2 * κ) * Real.sqrt (s *
          finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) * ‖K n a q‖) := by
  unfold jetRelativeMass
  refine ENNReal.tsum_le_tsum fun a => ?_
  let g := finiteVolumeMinimalLiftTuple Γ (n := n)
  let F : RGAnchoredPositionTuple (n + 1) → ℝ≥0∞ := fun z =>
    ‖finiteVolumeBulkLiftRelative Γ K (n + 1) a z‖ₑ *
      ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val)
  have hsupp : Function.support F ⊆ Set.range g := by
    intro z hz
    by_contra hna
    apply hz
    have hc : ¬ ∀ i : Fin (n + 1),
        z.val i.succ = finiteVolumeMinimalLift Γ (z.val i.succ : (ℤ × ℤ) ⧸ Γ) := by
      intro hall
      apply hna
      refine ⟨fun i => (z.val i.succ : (ℤ × ℤ) ⧸ Γ), Subtype.ext ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [g, finiteVolumeMinimalLiftTuple, Fin.cons_zero]
        exact z.property.symm
      · simp only [g, finiteVolumeMinimalLiftTuple, Fin.cons_succ]
        exact (hall j).symm
    simp only [F, finiteVolumeBulkLiftRelative]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), enorm_zero, zero_mul]
  have hval (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :
      finiteVolumeBulkLiftRelative Γ K (n + 1) a (g q) = K n a q := by
    have hq : (fun i => ((g q).val i.succ : (ℤ × ℤ) ⧸ Γ)) = q := by
      funext i
      simp only [g, finiteVolumeMinimalLiftTuple, Fin.cons_succ]
      exact finiteVolumeMinimalLift_mk Γ (q i)
    have hc : ∀ i : Fin (n + 1),
        (g q).val i.succ = finiteVolumeMinimalLift Γ ((g q).val i.succ : (ℤ × ℤ) ⧸ Γ) := by
      intro i
      have hi : ((g q).val i.succ : (ℤ × ℤ) ⧸ Γ) = q i := congrFun hq i
      rw [hi]
      simp only [g, finiteVolumeMinimalLiftTuple, Fin.cons_succ]
    simp only [finiteVolumeBulkLiftRelative]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), hq]
  change (∑' z, F z) ≤ _
  rw [← (finiteVolumeMinimalLiftTuple_injective Γ n).tsum_eq hsupp, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
  refine Finset.sum_le_sum fun q _ => ?_
  change ‖finiteVolumeBulkLiftRelative Γ K (n + 1) a (g q)‖ₑ *
    ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s (g q).val) ≤ _
  rw [hval]
  have hW2 : 0 ≤ s ^ jetWordOrder a * Real.exp ((2 * κ) * Real.sqrt (s *
      finiteVolumeJetDiameter Γ (Fin.cons 0 q))) := by positivity
  rw [ENNReal.ofReal_mul hW2, ofReal_norm, mul_comm]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs _)
  unfold jetPositionWeight
  apply Real.exp_le_exp.mpr
  have hd := jetPositionDiameter_minimalLift_le Γ q
  set d := finiteVolumeJetDiameter Γ (Fin.cons 0 q : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ)
  have hd0 : 0 ≤ d := NNReal.coe_nonneg _
  have hd' : s * (jetPositionDiameter (g q).val : ℝ) ≤ 2 * (s * d) := by
    calc s * (jetPositionDiameter (g q).val : ℝ) ≤ s * (2 * d) :=
          mul_le_mul_of_nonneg_left hd hs
      _ = 2 * (s * d) := by ring
  have h1 : Real.sqrt (s * (jetPositionDiameter (g q).val : ℝ)) ≤
      Real.sqrt 2 * Real.sqrt (s * d) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hd'
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : 0 ≤ Real.sqrt (s * d) := Real.sqrt_nonneg _
  calc κ * Real.sqrt (s * (jetPositionDiameter (g q).val : ℝ))
      ≤ κ * (Real.sqrt 2 * Real.sqrt (s * d)) := mul_le_mul_of_nonneg_left h1 hκ
    _ ≤ κ * (2 * Real.sqrt (s * d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) hκ
    _ = 2 * κ * Real.sqrt (s * d) := by ring

/-- A stretched exponential absorbs the two localization moments. -/
theorem finiteVolume_sq_one_add_sq_le_exp (β : ℝ) (hβ : 0 < β) (u : ℝ) (hu : 0 ≤ u) :
    (1 + u ^ 2) ^ 2 ≤ (2 + 48 / β ^ 4) * Real.exp (β * u) := by
  have hβu : 0 ≤ β * u := mul_nonneg hβ.le hu
  have h4 := Real.pow_div_factorial_le_exp _ hβu 4
  have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac, mul_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at h4
  have hβ4 : 0 < β ^ 4 := by positivity
  have hexp1 : 1 ≤ Real.exp (β * u) := Real.one_le_exp hβu
  have hu4 : u ^ 4 ≤ 24 / β ^ 4 * Real.exp (β * u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ4]
    linarith
  have h2 : 2 * u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
  have hexpand : (1 + u ^ 2) ^ 2 = 1 + 2 * u ^ 2 + u ^ 4 := by ring
  have hrhs : (2 + 48 / β ^ 4) * Real.exp (β * u) =
      2 * Real.exp (β * u) + 2 * (24 / β ^ 4 * Real.exp (β * u)) := by ring
  rw [hexpand, hrhs]
  linarith

/-- The initial moment weight is dominated by the diameter weight with
twice the decay constant. -/
theorem jetInitialMomentWeight_le_positionWeight {n : ℕ} (κ s : ℝ) (hκ : 0 < κ) (hs : 0 ≤ s)
    (x : Fin n → ℤ × ℤ) :
    jetInitialMomentWeight κ s x ≤ (2 + 48 / κ ^ 4) * jetPositionWeight (2 * κ) s x := by
  unfold jetInitialMomentWeight jetPositionWeight
  set d : ℝ := (jetPositionDiameter x : ℝ)
  have hsd : 0 ≤ s * d := mul_nonneg hs (NNReal.coe_nonneg _)
  set u := Real.sqrt (s * d)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = s * d := Real.sq_sqrt hsd
  have h := finiteVolume_sq_one_add_sq_le_exp κ hκ u hu
  rw [hu2] at h
  have he : Real.exp (2 * κ * u) = Real.exp (κ * u) * Real.exp (κ * u) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The initial moment mass of the lift is controlled by its relative
mass with twice the decay constant. -/
theorem finiteVolumeBulkLift_initialMomentMass_le (p : Fin 2 → ℝ × ℝ)
    (Γ : AddSubgroup (ℤ × ℤ))
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (κ s : ℝ) (hκ : 0 < κ) (hs : 0 ≤ s) (n : ℕ) :
    (finiteVolumeBulkLift p Γ K).initialMomentMass κ s n ≤
      ENNReal.ofReal (2 + 48 / κ ^ 4) *
        jetRelativeMass (finiteVolumeBulkLiftRelative Γ K) (2 * κ) s (n + 1) := by
  have hC : 0 ≤ 2 + 48 / κ ^ 4 := by positivity
  have H := JetKernel.ofRelative_mass_le p (finiteVolumeBulkLiftRelative Γ K) (2 * κ) s (n + 1)
  refine le_trans ?_ (mul_le_mul' le_rfl H)
  unfold JetKernel.initialMomentMass
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  change ‖(finiteVolumeBulkLift p Γ K).value (n + 2) a z.val‖ₑ *
      ENNReal.ofReal (s ^ jetWordOrder a * jetInitialMomentWeight κ s z.val) ≤
    ENNReal.ofReal (2 + 48 / κ ^ 4) *
      (‖(finiteVolumeBulkLift p Γ K).value (n + 2) a z.val‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight (2 * κ) s z.val))
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  have hw := jetInitialMomentWeight_le_positionWeight κ s hκ hs z.val
  have hp : 0 ≤ s ^ jetWordOrder a := pow_nonneg hs _
  nlinarith

/-- The degree weight of the source factorial is at most the doubled
degree weight of the quotient factorial. -/
theorem finiteVolume_degreeWeight_factorial_le (ρ s : ℝ) (_hρ : 0 ≤ ρ) (hs : 0 < s) (n : ℕ) :
    ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 1) : ℝ≥0∞))⁻¹ ≤
      ENNReal.ofReal ((2 * ρ) ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 2) : ℝ≥0∞))⁻¹ := by
  have hsp : 0 ≤ s ^ ((n + 2 : ℝ) / 2 - 2) := Real.rpow_nonneg hs.le _
  have hfac : ((Nat.factorial (n + 1) : ℝ≥0∞))⁻¹ =
      ((n + 2 : ℕ) : ℝ≥0∞) * ((Nat.factorial (n + 2) : ℝ≥0∞))⁻¹ := by
    rw [Nat.factorial_succ (n + 1), Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have h2 : ENNReal.ofReal ((2 * ρ) ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) =
      ((2 : ℝ≥0∞) ^ (n + 2)) * ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) := by
    rw [mul_pow, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp
  have hn : ((n + 2 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (n + 2) := by
    have h := Nat.lt_two_pow_self (n := n + 2)
    exact_mod_cast h.le
  rw [hfac, h2, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [mul_comm]
  exact mul_le_mul' hn le_rfl

/-- The fundamental-domain lift of a root-pinned quotient kernel has
initial moment norm at most the quotient row norm with decay constant
`4 κ` and degree weight `2 ρ`, up to the moment constant
`2 + 48 / κ ^ 4`. -/
theorem finiteVolumeBulkLift_initialMomentNorm_le (p : Fin 2 → ℝ × ℝ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (κ ρ s : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    (finiteVolumeBulkLift p Γ K).initialMomentNorm κ ρ s ≤
      ENNReal.ofReal (2 + 48 / κ ^ 4) * finiteVolumeJetRowNorm Γ K (4 * κ) (2 * ρ) s := by
  unfold JetKernel.initialMomentNorm finiteVolumeJetRowNorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hM := finiteVolumeBulkLift_initialMomentMass_le p Γ K κ s hκ hs.le n
  have hR := finiteVolumeBulkLiftRelative_mass_le Γ K (2 * κ) s (by positivity) hs.le n
  have h4 : 2 * (2 * κ) = 4 * κ := by ring
  rw [h4] at hR
  have hW := finiteVolume_degreeWeight_factorial_le ρ s hρ hs n
  calc ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 1) : ℝ≥0∞)⁻¹ *
          (finiteVolumeBulkLift p Γ K).initialMomentMass κ s n)
      ≤ ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 1) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 + 48 / κ ^ 4) *
          ∑' a : Fin (n + 2) → JetLeg, ENNReal.ofReal (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ,
            (s ^ jetWordOrder a * Real.exp ((4 * κ) * Real.sqrt (s *
              finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) * ‖K n a q‖))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hM.trans (mul_le_mul' le_rfl hR)))
    _ = ENNReal.ofReal (2 + 48 / κ ^ 4) *
        ((ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          (Nat.factorial (n + 1) : ℝ≥0∞)⁻¹) *
          ∑' a : Fin (n + 2) → JetLeg, ENNReal.ofReal (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ,
            (s ^ jetWordOrder a * Real.exp ((4 * κ) * Real.sqrt (s *
              finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) * ‖K n a q‖)) := by ring
    _ ≤ ENNReal.ofReal (2 + 48 / κ ^ 4) *
        ((ENNReal.ofReal ((2 * ρ) ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          (Nat.factorial (n + 2) : ℝ≥0∞)⁻¹) *
          ∑' a : Fin (n + 2) → JetLeg, ENNReal.ofReal (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ,
            (s ^ jetWordOrder a * Real.exp ((4 * κ) * Real.sqrt (s *
              finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) * ‖K n a q‖)) :=
        mul_le_mul' le_rfl (mul_le_mul' hW le_rfl)
    _ = _ := by ring

end TiltedIsing.Impl.RG
