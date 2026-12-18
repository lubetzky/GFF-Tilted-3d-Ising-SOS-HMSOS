-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalChartIdentity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedColorSum
import TiltedIsing.Impl.RG.JetKernelOneStepFinite
import Mathlib.Tactic

/-! # Differences in one actual selected chart input -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem normalizedQuotientContraction_eq_finite
    {L X : Type*} [Fintype L] [Fintype X] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : L × X → L × X → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) :
    jetKernelOneStepNormalizedContraction a g K =
      jetKernelOneStepNormalizedFiniteContraction a g Finset.univ K := by
  funext α x
  simp only [jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, tsum_fintype,
    jetKernelOneStepNormalizedFiniteContraction, smul_apply, Pi.smul_apply,
    smul_eq_mul, jetKernelOneStepFiniteContraction_apply]

/-- Replacing one input of the selected sourced datum puts its difference
inside the same signed contraction, with unchanged field and output factors. -/
theorem sourcedBBFRescaledDatumChart_sub_update
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    {r q n : ℕ} (hn : 2 ≤ n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (i : Fin (r + 1)) (U V : (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) :
    let chart := sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ hn a g
    chart (Function.update K i U) - chart (Function.update K i V) =
      chart (Function.update K i (U - V)) := by
  intro chart
  dsimp only [chart]
  simp_rw [← sourcedBBFRescaledRowChart_normalizedContraction, sourcedBBFRescaledRowChart_sub]
  congr 1
  simp_rw [normalizedQuotientContraction_eq_finite]
  let L := jetKernelOneStepNormalizedFiniteContraction a g Finset.univ
  exact (L.map_update_sub K i U V).symm

/-- A source child updated at fixed source positions stays in the same
allocation and colour sector. Its signed contribution is exactly the
contraction with the difference chart in that slot. -/
theorem JetKernelOneStepColorDatum.sourcedChart_sub_update
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m mOut r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (eOut : Fin mOut → Q[Γ]) (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (c : Fin (r + 1) → SourcedBBFChild Γ) (i : Fin (r + 1)) (e : Fin m → Q[Γ])
    (u v : SourcedJetChart Γ) :
    let f := d.sourcedChart Γ τ eOut κ ρ s cg hρ hs ζ g
    f (Function.update c i (.sourced m e u)) - f (Function.update c i (.sourced m e v)) =
      f (Function.update c i (.sourced m e (u - v))) := by
  intro f
  let K j := (c j).kernel τ κ s (d.degree j) (d.color j) (d.length j)
  let R (z : SourcedJetChart Γ) :=
    (SourcedBBFChild.sourced m e z).kernel τ κ s (d.degree i) (d.color i) (d.length i)
  have hK (z : SourcedJetChart Γ) :
      (fun j => (Function.update c i (.sourced m e z) j).kernel τ κ s
        (d.degree j) (d.color j) (d.length j)) = Function.update K i (R z) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, R]
    · simp only [Function.update_of_ne hj, K]
  have hR : R (u - v) = R u - R v := by
    funext α x
    simp only [R, SourcedBBFChild.kernel, SourcedBBFChild.input, Pi.sub_apply,
      sourcedBBFRescaledInput, lp.coeFn_sub]
    split_ifs <;> simp [mul_sub]
  dsimp only [f, JetKernelOneStepColorDatum.sourcedChart]
  rw [hK, hK, hK, hR]
  exact sourcedBBFRescaledDatumChart_sub_update Γ eOut κ ρ s cg hρ hs ζ d.nonconstant
    d.family g K i (R u) (R v)

/-- The finite selection and colour sum preserves the exact replacement
identity for a single sourced chart. -/
theorem sourcedBBFColorChartSum_sub_update
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m mOut r : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (eOut : Fin mOut → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (dg : Fin (r + 1) → ℕ)
    (c : Fin (r + 1) → SourcedBBFChild Γ) (i : Fin (r + 1)) (e : Fin m → Q[Γ])
    (u v : SourcedJetChart Γ) :
    let f := sourcedBBFColorChartSum Γ τ eOut κ ρ s cg hρ hs ζ g dg
    f (Function.update c i (.sourced m e u)) - f (Function.update c i (.sourced m e v)) =
      f (Function.update c i (.sourced m e (u - v))) := by
  intro f
  dsimp only [f, sourcedBBFColorChartSum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (jetKernelOneStepDatumOfFiber (by omega) dg j.1.val j.2.1 j.2.2).sourcedChart_sub_update
      Γ τ eOut κ ρ s cg hρ hs ζ g c i e u v

/-- Root the fixed-degree response at the changed sourced child. The other
sourced children retain the point costs for their parent lines. -/
theorem sourcedBBFColorChartSum_sub_update_norm_le_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m mOut r : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (eOut : Fin mOut → Q[Γ])
    (κ ρ s cg Λ P : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (hΛ : 0 ≤ Λ) (hP : 0 ≤ P) (ζ : ℂ) (hζ : ζ ≠ 0)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (hPoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (dg : Fin (r + 1) → ℕ) (c : Fin (r + 1) → SourcedBBFChild Γ)
    (root : Fin (r + 1)) (e : Fin m → Q[Γ]) (u v : SourcedJetChart Γ) :
    let c' := Function.update c root (.sourced m e (u - v))
    Set.range eOut ⊆ ⋃ i, Set.range (c' i).src →
    let f := sourcedBBFColorChartSum Γ τ eOut κ ρ s cg hρ hs ζ g dg
    let pins := (Finset.univ : Finset {i : Fin (r + 1) // i ≠ root}).filter
      (fun i => (c i.val).IsSourced)
    ‖f (Function.update c root (.sourced m e u)) - f (Function.update c root (.sourced m e v))‖ ≤
      jetKernelOneStepCountedBranching (fun i => dg i + 2)
        (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) 1 *
      (((s ^ 2 * P) ^ pins.card * Λ ^ (r - pins.card)) *
        (sourcedJetChartDegreeMass Γ (u - v) (dg root) *
          ∏ i : {i : Fin (r + 1) // i ≠ root}, (c i.val).degreeMass (dg i.val))) := by
  intro c' hOut f pins
  have hroot : (c' root).IsSourced := by simp only [c', Function.update_self, SourcedBBFChild.IsSourced]
  have ⟨h1, h2⟩ := sourcedBBFColorChartSum_counted_of_point Γ τ hτ g ht U V hg hU hV
    κ ρ s cg Λ P hκ hρ hs hcg hΛ hP hgl hPoint ζ hζ dg c' root hroot eOut hOut
  rw [show _ - _ = f c' from sourcedBBFColorChartSum_sub_update Γ τ eOut κ ρ s cg
    hρ hs ζ g dg c root e u v]
  refine h1.trans (h2.trans_eq ?_)
  have hpins (i : {i : Fin (r + 1) // i ≠ root}) : c' i.val = c i.val :=
    Function.update_of_ne i.property _ _
  simp_rw [hpins]
  rw [← Finset.mul_prod_erase _ (fun i => (c' i).degreeMass (dg i)) (Finset.mem_univ root)]
  have hRest : (∏ i : {j : Fin (r + 1) // j ≠ root}, (c' i.val).degreeMass (dg i.val)) =
      ∏ i ∈ Finset.univ.erase root, (c' i).degreeMass (dg i) :=
    (Finset.prod_subtype _ (fun i => by simp) (fun i => (c' i).degreeMass (dg i))).symm
  rw [← hRest]
  simp only [hpins]
  simp only [c', Function.update_self, SourcedBBFChild.degreeMass, pins]

end TiltedIsing.Impl.RG
