-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepGram
public import TiltedIsing.Impl.RG.JetKernelPretrimNorm
import Mathlib.Tactic

/-!
# Exact jet and spatial rescalings for the concrete carrier

Eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
The position lattice is unchanged. In particular, normalizing the Gram
constant also changes a tree-line sum by `s⁻²`; the dimensionless
spatial measure contributes `s²` per tree edge.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Absorb the derivative powers into the actual kernel, on every sector. -/
@[expose] noncomputable def JetKernel.rescaleJets {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (s : ℝ) : JetKernel p where
  value n a x := (s : ℂ) ^ jetWordOrder a * K.value n a x
  antisymmetric n a x π := by
    have ho : jetWordOrder (a ∘ π) = jetWordOrder a :=
      Equiv.sum_comp π (fun i => (a i).2.order)
    rw [ho, K.antisymmetric]
    ring
  support n a h x := by rw [K.support n a h x, mul_zero]
  translate n a x z := by rw [K.translate]; ring

/-- `K` is any concrete carrier element, `s≥0` is the
shell scale, and `a` is the full derivative word. The norm includes the
actual current-scale spatial weight and all relative lattice positions.
No finiteness assumption is needed for this ENNReal identity. -/
theorem JetKernel.rescaleJets_sectorNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    ((K.rescaleJets s).sector (n + 1) a).pinnedNorm
      (fun z => jetPositionWeight κ s z.val) = K.sectorNorm κ s n a := by
  rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0,
    K.sectorNorm_eq_at κ s n a 0]
  apply tsum_congr
  intro z
  simp only [JetKernel.sector,
    JetKernel.rescaleJets, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs]
  congr 1
  ring

/-- The pre-trimming spatial weight is at `s`, while
the jet powers are at `s/2`. Rescaling at `s` therefore leaves exactly
`2⁻|m|`. This is an equality, including infinite sector masses. -/
theorem JetKernel.rescaleJets_pretrim_sector {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    ((K.rescaleJets s).sector (n + 1) a).pinnedNorm
      (fun z => (1 / 2 : ℝ) ^ jetWordOrder a * jetPositionWeight κ s z.val) =
    (K.sector (n + 1) a).pinnedNorm
      (fun z => (s / 2) ^ jetWordOrder a * jetPositionWeight κ s z.val) := by
  rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0,
    RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  apply tsum_congr
  intro z
  simp only [JetKernel.sector,
    JetKernel.rescaleJets, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs, div_pow]
  congr 1
  ring

/-- The entire concrete input norm, with every sector,
is the unjetted spatial mass of the rescaled rows. Degree factorials,
engineering powers and the full jet-word sum remain in the identity. -/
theorem JetKernel.normAt_rescaleJets {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    K.normAt κ ρ s = ∑' n : ℕ,
      ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 2) : ENNReal)⁻¹ *
          ∑' a : Fin (n + 2) → JetLeg,
            ((K.rescaleJets s).sector (n + 2) a).pinnedNorm
              (fun z => jetPositionWeight κ s z.val)) := by
  simp only [rescaleJets_sectorNorm K κ s hs, normAt, degreeNorm]

/-- The complete pre-trimming norm after jet rescaling
uses next-scale engineering powers, the current spatial weight, and
the exact remaining factor `2⁻|m|`. This includes infinite norms. -/
theorem JetKernel.pretrimNorm_rescaleJets {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    K.pretrimNorm κ ρ s = ∑' n : ℕ,
      ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 2) : ENNReal)⁻¹ *
          ∑' a : Fin (n + 2) → JetLeg,
            ((K.rescaleJets s).sector (n + 2) a).pinnedNorm
              (fun z => (1 / 2 : ℝ) ^ jetWordOrder a * jetPositionWeight κ s z.val)) := by
  simp only [rescaleJets_pretrim_sector K κ s hs, pretrimNorm, pretrimDegreeNorm]

/-- The jet-rescaled covariance, before Gram normalization. -/
@[expose] noncomputable def jetKernelOneStepJetPairing
    (s : ℝ) (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (l m : JetLeg × (ℤ × ℤ)) : ℂ :=
  ((s : ℂ) ^ l.1.2.order)⁻¹ * ((s : ℂ) ^ m.1.2.order)⁻¹ * g l m

/-- (G2) on the actual jet-labelled lattice rows gives
the exact rescaled pairing and uniform row norm `sqrt(cΓ*s)`.
The Hilbert space is unchanged, and no determinant minor is used. -/
theorem jetKernelOneStep_concrete_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s cΓ : ℝ) (hs : 0 < s)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order) :
    let Ar := jetKernelOneStepRescaledVector s (fun l => l.1.2.order) A
    let Br := jetKernelOneStepRescaledVector s (fun l => l.1.2.order) B
    (∀ l m, jetKernelOneStepJetPairing s g l m = ⟪Ar l, Br m⟫_ℂ) ∧
    (∀ l, ‖Ar l‖ ≤ Real.sqrt (cΓ * s)) ∧
    (∀ l, ‖Br l‖ ≤ Real.sqrt (cΓ * s)) := by
  refine ⟨?_, jetKernelOneStep_rescaled_norm s _ _ A hs hA,
    jetKernelOneStep_rescaled_norm s _ _ B hs hB⟩
  intro l m
  rw [jetKernelOneStep_rescaled_inner]
  simp only [jetKernelOneStepJetPairing, hg]

/-- Rescaled physical jet rows have Gram constant
`cΓ*s` on the whole interpolated determinant. Both interpolation
vectors have norm one, including repeated field labels or positions. -/
theorem jetKernelOneStep_concrete_det_bound
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s cΓ : ℝ) (hs : 0 < s) (hcΓ : 0 ≤ cΓ)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    {n : ℕ} (r c : Fin n → JetLeg × (ℤ × ℤ)) (u v : Fin n → E)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    ‖(Matrix.of fun i j => ⟪u i, v j⟫_ℂ *
      jetKernelOneStepJetPairing s g (r i) (c j)).det‖ ≤ (cΓ * s) ^ n := by
  simpa only [jetKernelOneStepJetPairing, hg,
    Real.sq_sqrt (mul_nonneg hcΓ hs.le)] using
    (jetKernelOneStep_interpolated_det_bound s (Real.sqrt (cΓ * s))
      (fun l => l.1.2.order) (fun l => l.1.2.order) A B hs
      (Real.sqrt_nonneg _) hA hB r c u v hu hv)

/-- A differentiated tree line has total jet order `d`.
After removing its two jet powers its exact weighted sum is divided by
`s^d`, so (G1) gives `c₁/s`, uniformly in both derivative labels. -/
theorem jetKernelOneStep_rescaled_tree_line
    (s c₁ : ℝ) (hs : 0 < s) (d : ℕ) (g : ℤ × ℤ → ℂ)
    (w : ℤ × ℤ → ℝ)
    (hg : (∑' x, ‖g x‖ * w x) ≤ c₁ * s ^ d / s) :
    (∑' x, ‖((s : ℂ) ^ d)⁻¹ * g x‖ * w x) =
      (s ^ d)⁻¹ * ∑' x, ‖g x‖ * w x ∧
    (∑' x, ‖((s : ℂ) ^ d)⁻¹ * g x‖ * w x) ≤ c₁ / s := by
  have he : (∑' x, ‖((s : ℂ) ^ d)⁻¹ * g x‖ * w x) =
      (s ^ d)⁻¹ * ∑' x, ‖g x‖ * w x := by
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, mul_assoc, tsum_mul_left]
  refine ⟨he, ?_⟩
  rw [he]
  apply (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq
  field_simp

/-- After division by the Gram constant `cΓ*s`, the
dimensionless tree row has measure factor `s²` and norm `c₁/cΓ`.
The equality retains the scale factor rather than reindexing the lattice. -/
theorem jetKernelOneStep_dimensionless_tree_line
    (s c₁ cΓ : ℝ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (g : ℤ × ℤ → ℂ) (w : ℤ × ℤ → ℝ)
    (hg : (∑' x, ‖g x‖ * w x) ≤ c₁ / s) :
    (∑' x, s ^ 2 * (‖g x‖ / (cΓ * s)) * w x) =
      (s / cΓ) * ∑' x, ‖g x‖ * w x ∧
    (∑' x, s ^ 2 * (‖g x‖ / (cΓ * s)) * w x) ≤ c₁ / cΓ := by
  have he : (∑' x, s ^ 2 * (‖g x‖ / (cΓ * s)) * w x) =
      (s / cΓ) * ∑' x, ‖g x‖ * w x := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    field_simp
  refine ⟨he, ?_⟩
  rw [he]
  apply (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq
  field_simp

end TiltedIsing.Impl.RG
