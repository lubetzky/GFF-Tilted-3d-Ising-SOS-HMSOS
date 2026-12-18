-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedDatumTransport
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFColorSum
import Mathlib.Tactic

/-! # Transport of the normalized winding row to the weighted output chart -/

public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The restoration of the physical field factors on each selected
coefficient, including the perturbation factorial, absorption and gauge. -/
@[expose] noncomputable def finiteVolumeBBFOutputFactor
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (ρ s cΓ : ℝ) (ζ : ℂ) (r q n : ℕ) (α : Fin (n + 2) → JetLeg)
    (x : Fin (n + 1) → Q[Γ]) : ℂ :=
  (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
    (∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j))⁻¹ *
    (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)⁻¹

/-- At one selected degree, scale arbitrary signed rows by the same
factors as the actual normalized output and encode them in its chart. -/
@[expose] noncomputable def finiteVolumeBBFEncodeSelectedRow
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) (r q : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (F : (Fin n → JetLeg) → (Fin n → Q[Γ]) → ℂ) : FiniteVolumeJetChart Γ := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      exact finiteVolumeJetChartOfDegree Γ κ ρ (s / 2) hρ (by positivity) n
        (fun α x => finiteVolumeBBFOutputFactor Γ τ ρ s cΓ ζ r q n α x * F α (Fin.cons 0 x))

/-- The normalized selected output uses this coefficient map. -/
theorem finiteVolumeBBFRescaledDatumChart_eq_encode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) {r q n : ℕ} (hn : 2 ≤ n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (U : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) :
    finiteVolumeBBFRescaledDatumChart Γ τ κ ρ s cΓ hρ hs ζ hn a J U =
      finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cΓ hρ hs ζ r q hn
        (jetKernelOneStepNormalizedContraction a J U) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n => rfl

/-- The coefficientwise difference of two selected rows is preserved
by the physical normalization. Only the anchored rows are used. -/
theorem finiteVolumeBBFEncodeSelectedRow_sub
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) (r q : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (A B W : (Fin n → JetLeg) → (Fin n → Q[Γ]) → ℂ)
    (h : ∀ α x, x ⟨0, by omega⟩ = 0 → A α x - B α x = W α x) :
    finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cΓ hρ hs ζ r q hn A -
      finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cΓ hρ hs ζ r q hn B =
        finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cΓ hρ hs ζ r q hn W := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      apply lp.ext
      funext i
      obtain ⟨k, α, x⟩ := i
      let Z := finiteVolumeBBFOutputFactor Γ τ ρ s cΓ ζ r q n
      let f (F : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) :=
        finiteVolumeJetRowsOfDegree Γ n (fun β y => Z β y * F β (Fin.cons 0 y))
      let w : ℂ := finiteVolumeJetChartWeight Γ κ ρ (s / 2) ⟨k, α, x⟩
      change w * f A k α x - w * f B k α x = w * f W k α x
      by_cases e : n = k
      · subst k
        simp only [f, finiteVolumeJetRowsOfDegree, dite_eq_left True.intro, ← mul_sub, h α (Fin.cons 0 x) rfl]
      · simp only [f, finiteVolumeJetRowsOfDegree, e, dite_false, Pi.zero_apply, mul_zero, sub_zero]

/-- The finite sum over retained selections and colors transports
the selected differences into the actual localized canonical chart. -/
theorem finiteVolumeBBFColorChartSum_localized_sub_eq_winding
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) {r : ℕ}
    (d : Fin (r + 1) → ℕ) (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    let I := Σ (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val),
      JetKernelOneStepColorFiber d e.val S
    let datum (i : I) := jetKernelOneStepDatumOfFiber (by omega) d i.1.val i.2.1 i.2.2
    ∀ (B W : (i : I) → (Fin (datum i).external → JetLeg) →
        (Fin (datum i).external → Q[Γ]) → ℂ)
      (correction : FiniteVolumeJetChart Γ),
    (∀ i α x, x ⟨0, by have := (datum i).nonconstant; omega⟩ = 0 →
      jetKernelOneStepNormalizedContraction (datum i).family J
        ((datum i).quotientInput Γ τ κ s u) α x - B i α x = W i α x) →
    let encoding i := finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cΓ hρ hs ζ
      r (datum i).pairs (datum i).nonconstant
    (finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ J d u - correction) -
      ((∑ i, encoding i (B i)) - correction) = ∑ i, encoding i (W i) := by
  intro I datum B W correction h encoding
  apply finiteVolumeBBFCanonicalChart_localized_sub_eq_sum Γ
    (fun i : I => (datum i).quotientChart Γ τ κ ρ s cΓ hρ hs ζ J u)
    (fun i : I => encoding i (B i)) (fun i : I => encoding i (W i)) correction
  intro i
  rw [JetKernelOneStepColorDatum.quotientChart, finiteVolumeBBFRescaledDatumChart_eq_encode]
  exact finiteVolumeBBFEncodeSelectedRow_sub Γ τ κ ρ s cΓ hρ hs ζ r
    (datum i).pairs (datum i).nonconstant _ _ _ (h i)

end TiltedIsing.Impl.RG
