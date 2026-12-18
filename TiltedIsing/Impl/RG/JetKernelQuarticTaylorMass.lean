-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorMass
import Mathlib.Tactic

/-!
# The quartic telescope as a single sampled output row
 The support in the ordered quartic
coefficient is exactly the image of its sampled output tuple. Thus a
sum over all three free output positions reduces to the one sampling
sum, with constant one.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The sampled quartic output still has its original zero anchor. -/
@[expose] def jetQuarticTaylorOutput (z : RGAnchoredPositionTuple 3)
    (j : Fin 3) (y : ℤ × ℤ) : RGAnchoredPositionTuple 3 :=
  ⟨jetTaylorOutput z j.succ y, by
    have hne : (0 : Fin 4) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
    change (if (0 : Fin 4) = j.succ then y else
      if (0 : Fin 4).val < j.succ.val then 0 else z.val 0) = 0
    rw [if_neg hne, if_pos (by simp)]⟩

/-- The support condition in the quartic case is precisely the sampled output tuple. -/
theorem jetQuarticTelescopeSupport_iff (j : Fin 3)
    (x z : RGAnchoredPositionTuple 3) :
    jetQuarticTelescopeSupport j x.val z ↔
      x = jetQuarticTaylorOutput z j (x.val j.succ) := by
  constructor
  · intro hx
    apply Subtype.ext
    funext i
    change x.val i = jetTaylorOutput z j.succ (x.val j.succ) i
    unfold jetTaylorOutput
    split_ifs with he hl
    · rw [he]
    · exact hx.1 i hl
    · exact hx.2 i (by have := i.isLt; have := j.isLt; omega)
  · intro hx
    constructor
    · intro i hi
      have he := congrArg (fun a : RGAnchoredPositionTuple 3 => a.val i) hx
      change x.val i = (if i = j.succ then x.val j.succ else
        if i.val < j.succ.val then 0 else z.val i) at he
      rw [if_neg (show i ≠ j.succ by omega), if_pos hi] at he
      exact he
    · intro i hi
      have he := congrArg (fun a : RGAnchoredPositionTuple 3 => a.val i) hx
      change x.val i = (if i = j.succ then x.val j.succ else
        if i.val < j.succ.val then 0 else z.val i) at he
      rw [if_neg (show i ≠ j.succ by omega), if_neg (by omega)] at he
      exact he

/-- There is exactly one free output coordinate on the support of a
quartic telescope term, including when flavor labels are repeated. -/
@[expose] def jetQuarticTelescopeEquiv (j : Fin 3) (z : RGAnchoredPositionTuple 3) :
    {x : RGAnchoredPositionTuple 3 // jetQuarticTelescopeSupport j x.val z} ≃ ℤ × ℤ where
  toFun x := x.val.val j.succ
  invFun y := ⟨jetQuarticTaylorOutput z j y, by
    apply (jetQuarticTelescopeSupport_iff j _ z).mpr
    congr 1
    simp [jetQuarticTaylorOutput, jetTaylorOutput]⟩
  left_inv x := by
    apply Subtype.ext
    exact ((jetQuarticTelescopeSupport_iff j x.val z).mp x.property).symm
  right_inv y := by simp [jetQuarticTaylorOutput, jetTaylorOutput]

/-- An arbitrary nonnegative output row with the actual quartic-case support
reduces exactly to its one-coordinate sampling sum. -/
theorem jetQuarticTelescope_tsum (j : Fin 3) (z : RGAnchoredPositionTuple 3)
    (F : RGAnchoredPositionTuple 3 → ENNReal) :
    (∑' x : RGAnchoredPositionTuple 3,
      if jetQuarticTelescopeSupport j x.val z then F x else 0) =
        ∑' y : ℤ × ℤ, F (jetQuarticTaylorOutput z j y) := by
  have hh := tsum_subtype {x : RGAnchoredPositionTuple 3 |
    jetQuarticTelescopeSupport j x.val z} F
  simp only [Set.indicator_apply, Set.mem_setOf_eq] at hh
  rw [← hh]
  exact ((jetQuarticTelescopeEquiv j z).symm.tsum_eq
    (fun x => F x.val)).symm

/-- Full output-position row estimate for a quartic telescope term.
The support, monomial and integral are those used in the constructed
quartic trimming coefficient, and no output symmetry is assumed. -/
theorem jetQuarticTaylorRow_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ M : ℝ, 0 < M ∧ ∀ (D : InfraredShellData) (h : ℕ),
        JetSamplingKernel.Valid D (h + 1) →
        ∀ (z : RGAnchoredPositionTuple 3) (j : Fin 3) (e : Fin 2),
        (∑' x : RGAnchoredPositionTuple 3,
          ENNReal.ofReal (infraredScale D (h + 1) *
            jetPositionWeight κ (infraredScale D (h + 1)) x.val) *
          ‖(if jetQuarticTelescopeSupport j x.val z then
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
              jetTaylorSampling D (h + 1) 1 (z.val j.succ) (x.val j.succ)
            else 0 : ℂ)‖ₑ) ≤
          ENNReal.ofReal (C * M * jetPositionWeight κ (infraredScale D h) z.val) := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetTaylorSampling_moment_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc
  obtain ⟨M, hM, hm⟩ := hb κ hκ hκc
  refine ⟨M, hM, ?_⟩
  intro D h hd z j e
  have ht : 0 ≤ infraredScale D (h + 1) :=
    (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ (h + 1))).le
  have he : (JetMultiIndex.unit e).order = 1 := by
    fin_cases e <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]
  have hh := hm D h hd 3 z j.succ (JetMultiIndex.unit e)
  rw [he, pow_one] at hh
  calc
    _ = ∑' x : RGAnchoredPositionTuple 3,
        if jetQuarticTelescopeSupport j x.val z then
          ENNReal.ofReal (infraredScale D (h + 1) *
            jetPositionWeight κ (infraredScale D (h + 1)) x.val) *
          ‖jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D (h + 1) 1 (z.val j.succ) (x.val j.succ)‖ₑ else 0 := by
      apply tsum_congr
      intro x
      split_ifs <;> simp
    _ ≤ _ := by
      rw [jetQuarticTelescope_tsum]
      convert hh using 1
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      simp only [jetQuarticTaylorOutput, jetTaylorOutput, if_pos rfl, enorm_mul,
        ENNReal.ofReal_mul ht, ofReal_norm]
      ac_rfl

/-- One quartic ordered Taylor branch, with the full input-position
sum and exactly the support used by `quarticTrimCoefficient`. -/
@[expose] noncomputable def jetQuarticTaylorTerm
    (A : RGAnchoredPositionTuple 3 → ℂ) (D : InfraredShellData) (k : ℕ)
    (j : Fin 3) (e : Fin 2) (x : RGAnchoredPositionTuple 3) : ℂ :=
  ∑' z : RGAnchoredPositionTuple 3,
    if jetQuarticTelescopeSupport j x.val z then
      A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
        jetTaylorSampling D k 1 (z.val j.succ) (x.val j.succ)
    else 0

/-- The complete spatial mass of an actual quartic Taylor branch is
controlled by the input's weighted mass. The six choices of `(j,e)`
are left explicit for the finite-word assembly. -/
theorem jetQuarticTaylorTerm_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ M : ℝ, 0 < M ∧ ∀ (D : InfraredShellData) (h : ℕ),
        JetSamplingKernel.Valid D (h + 1) →
        ∀ (A : RGAnchoredPositionTuple 3 → ℂ) (j : Fin 3) (e : Fin 2),
        (∑' x : RGAnchoredPositionTuple 3,
          ENNReal.ofReal (infraredScale D (h + 1) *
            jetPositionWeight κ (infraredScale D (h + 1)) x.val) *
            ‖jetQuarticTaylorTerm A D (h + 1) j e x‖ₑ) ≤
          ENNReal.ofReal (C * M) * ∑' z : RGAnchoredPositionTuple 3,
            ENNReal.ofReal (jetPositionWeight κ (infraredScale D h) z.val) * ‖A z‖ₑ := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetQuarticTaylorRow_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc
  obtain ⟨M, hM, hm⟩ := hb κ hκ hκc
  refine ⟨M, hM, ?_⟩
  intro D h hd A j e
  let B := fun z x : RGAnchoredPositionTuple 3 =>
    if jetQuarticTelescopeSupport j x.val z then
      jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
        jetTaylorSampling D (h + 1) 1 (z.val j.succ) (x.val j.succ)
    else 0
  have hrow (z : RGAnchoredPositionTuple 3) :
      (∑' x : RGAnchoredPositionTuple 3,
        ENNReal.ofReal (infraredScale D (h + 1) *
          jetPositionWeight κ (infraredScale D (h + 1)) x.val) * ‖B z x‖ₑ) ≤
        ENNReal.ofReal (C * M) *
          ENNReal.ofReal (jetPositionWeight κ (infraredScale D h) z.val) := by
    rw [← ENNReal.ofReal_mul (mul_pos hC hM).le]
    exact hm D h hd z j e
  have hh := jetWeightedSeriesRow_bound A B
    (fun z => ENNReal.ofReal (jetPositionWeight κ (infraredScale D h) z.val))
    (fun x => ENNReal.ofReal (infraredScale D (h + 1) *
      jetPositionWeight κ (infraredScale D (h + 1)) x.val))
    (ENNReal.ofReal (C * M)) hrow
  convert hh using 1
  congr 1
  funext x
  congr 1
  congr 1
  unfold jetQuarticTaylorTerm
  apply tsum_congr
  intro z
  dsimp only [B]
  split_ifs <;> ring

end TiltedIsing.Impl.RG
