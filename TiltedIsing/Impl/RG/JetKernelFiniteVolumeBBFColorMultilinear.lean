-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFColorSum
import Mathlib.Tactic

/-! # Multilinearity of the actual normalized quotient selections -/

public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private noncomputable def quotientInputLinear
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ s : ℝ) (i : Fin (r + 1)) : FiniteVolumeJetChart Γ →ₗ[ℂ]
      ((Fin (d.family.words i).length → JetLeg) →
        (Fin (d.family.words i).length → Q[Γ]) → ℂ) where
  toFun u := d.quotientInput Γ twist κ s (fun _ => u) i
  map_add' u v := by
    funext α x
    simp only [JetKernelOneStepColorDatum.quotientInput, finiteVolumeBBFRescaledInput,
      Pi.add_apply, lp.coeFn_add]
    split_ifs
    · ring
    · simp
  map_smul' c u := by
    funext α x
    simp only [JetKernelOneStepColorDatum.quotientInput, finiteVolumeBBFRescaledInput,
      Pi.smul_apply, lp.coeFn_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · simp

private noncomputable def normalizedDatumEncode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) (r q n : ℕ) :
    ((Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) →ₗ[ℂ] FiniteVolumeJetChart Γ := by
  let c (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :=
    (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
      (∏ j, finiteVolumeBBFLegGauge Γ twist (α j.succ).1 (x j))⁻¹ *
      (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
        (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)⁻¹
  let enc (F : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) :=
    finiteVolumeJetChartOfDegree Γ κ ρ (s / 2) hρ (by positivity) n
      (fun α x => c α x * F α (Fin.cons 0 x))
  refine { toFun := enc, map_add' := ?_, map_smul' := ?_ }
  · intro F G
    apply Subtype.ext
    funext ⟨k, α, x⟩
    change _ * finiteVolumeJetRowsOfDegree Γ n (fun a y => c a y *
      (F + G) a (Fin.cons 0 y)) k α x =
      _ * finiteVolumeJetRowsOfDegree Γ n (fun a y => c a y * F a (Fin.cons 0 y)) k α x +
      _ * finiteVolumeJetRowsOfDegree Γ n (fun a y => c a y * G a (Fin.cons 0 y)) k α x
    by_cases hk : n = k
    · subst k
      simp only [finiteVolumeJetRowsOfDegree, dite_eq_left True.intro, Pi.add_apply, mul_add]
    · simp [finiteVolumeJetRowsOfDegree, hk]
  · intro b F
    apply Subtype.ext
    funext ⟨k, α, x⟩
    change _ * finiteVolumeJetRowsOfDegree Γ n (fun a y => c a y *
      (b • F) a (Fin.cons 0 y)) k α x =
      b * (_ * finiteVolumeJetRowsOfDegree Γ n (fun a y => c a y * F a (Fin.cons 0 y)) k α x)
    by_cases hk : n = k
    · subst k
      simp only [finiteVolumeJetRowsOfDegree, dite_eq_left True.intro, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [finiteVolumeJetRowsOfDegree, hk]

private noncomputable def normalizedDatumEncodeOfDegree
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (r q n : ℕ) (hn : 2 ≤ n) :
    ((Fin n → JetLeg) → (Fin n → Q[Γ]) → ℂ) →ₗ[ℂ] FiniteVolumeJetChart Γ := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n => exact normalizedDatumEncode Γ twist κ ρ s cΓ hρ hs ζ r q n

private theorem normalizedDatumEncodeOfDegree_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    {r q n : ℕ} (hn : 2 ≤ n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) :
    normalizedDatumEncodeOfDegree Γ twist κ ρ s cΓ hρ hs ζ r q n hn
      (jetKernelOneStepNormalizedContraction a g K) =
        finiteVolumeBBFRescaledDatumChart Γ twist κ ρ s cΓ hρ hs ζ hn a g K := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n => rfl

/-- The same selected chart used by the signed norm count is genuinely
multilinear on incoming weighted quotient charts. -/
noncomputable def JetKernelOneStepColorDatum.quotientChartMultilinear
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) :
    MultilinearMap ℂ (fun _ : Fin (r + 1) => FiniteVolumeJetChart Γ) (FiniteVolumeJetChart Γ) :=
  (normalizedDatumEncodeOfDegree Γ twist κ ρ s cΓ hρ hs ζ r d.pairs d.external
    d.nonconstant).compMultilinearMap
    ((jetKernelOneStepNormalizedFiniteContraction d.family g Finset.univ).compLinearMap
      (quotientInputLinear d Γ twist κ s))

theorem JetKernelOneStepColorDatum.quotientChartMultilinear_apply
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    d.quotientChartMultilinear Γ twist κ ρ s cΓ hρ hs ζ g u =
      d.quotientChart Γ twist κ ρ s cΓ hρ hs ζ g u := by
  change normalizedDatumEncodeOfDegree Γ twist κ ρ s cΓ hρ hs ζ r d.pairs d.external
    d.nonconstant ((jetKernelOneStepNormalizedFiniteContraction d.family g Finset.univ)
      (fun i => quotientInputLinear d Γ twist κ s i (u i))) = _
  rw [show jetKernelOneStepNormalizedFiniteContraction d.family g Finset.univ
      (fun i => quotientInputLinear d Γ twist κ s i (u i)) =
      jetKernelOneStepNormalizedContraction d.family g (d.quotientInput Γ twist κ s u) by
    funext α x
    simp only [jetKernelOneStepNormalizedFiniteContraction, MultilinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, jetKernelOneStepFiniteContraction_apply,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, tsum_fintype]
    rfl]
  exact normalizedDatumEncodeOfDegree_eq Γ twist κ ρ s cΓ hρ hs ζ d.nonconstant
    d.family g (d.quotientInput Γ twist κ s u)

end TiltedIsing.Impl.RG
