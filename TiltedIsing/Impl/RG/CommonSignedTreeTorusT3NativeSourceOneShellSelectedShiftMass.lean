-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftConvergence
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftSum

/-! # Counted shift mass of the mixed selected word -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- In a mixed selected datum, the child-shift scores sum with the same
pinned bulk and planar colour masses as the residual comparison.
The line and period separation estimates provide the decay factor. -/
theorem JetKernelOneStepColorDatum.mixedChildShift_sum_le_of_norm
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ s lam B : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ) (hs : 0 < s) (hB : 0 ≤ B)
    (V : Fin (r + 1) → JetKernel p) (hV : ∀ i, (V i).FiniteAt (κ + c) ρ s)
    (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (F : Fin (r + 1) → PlanarSourcedJetRows)
    (hF : ∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤)
    (heven : ∀ i, Even (d.degree i + 2))
    (root : Fin (r + 1)) (hroot : 0 < m root)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l b, g (l.1, l.2 + t) (b.1, b.2 + t) = g l b)
    (hS : ∀ l b, Summable (fun z => ‖g (l, z) (b, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z))
    (hL : ∀ l b, (∑' z, ‖g (l, z) (b, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ B / s ^ 2)
    {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ) (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (hsep : ∀ i (j₁ : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ), γ ≠ 0 →
      lam ≤ ‖rgIntegerDisplacement (e i j₁ + γ.val - e root j₀)‖) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let u (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)
    let Nm i := if m i = 0 then (d.family.words i).length.factorial * d.inputMass V (κ + c) s u i
      else (d.degree i + 2).factorial *
        (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm (e i) (F i) (κ + c) ρ s
          (d.color i) a x)).toReal
    let score (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      ∑ h, sourcedChildShiftScore Γ d.family h g root m K eOut κ s v
    Summable score ∧ (∑' v, score v) ≤ Real.exp (-(c * Real.sqrt (s * lam))) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
          Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
        ((∏ i, Nm i) * B ^ r)) := by
  intro τ χ K u Nm score
  obtain ⟨hMass, hRow, _, hRoot, hShift⟩ := d.mixedAnchor_profiles_of_norm Γ θ hθ
    (κ + c) ρ s hρ hs V hV m e F hF heven root hroot pivot
  have hKs := sourcedShiftSlot_summable_of_pinned_anchor Γ d.family root pivot e K (κ + c) s hs hRow
  let Aroot (P : {y : Fin (d.family.words root).length → JetLeg × (ℤ × ℤ) //
      (y (pivot root)).2 = 0} × (ℤ × ℤ)) :=
    (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (sourcedNoSources root) (fun j => (P.1.val j).2 + P.2)))) *
      ‖sourcedShiftInput Γ d.family root e K (κ + c) s root (fun j => (P.1.val j).1)
        (fun j => (P.1.val j).2 + P.2)‖
  have hRoot' : HasSum Aroot (Nm root) := hRoot.congr_fun (fun P => by
    dsimp only [Aroot]
    rw [mul_assoc, sourcedShiftInput_weighted_norm_of_trivial Γ d.family root e K (κ + c) s root
      (Or.inl rfl), ← mul_assoc])
  exact sourcedChildShiftScore_sum_le_single_weight Γ d.family root pivot g hg e K eOut hOut
    κ c s lam B hκ hc hs hB hroot hsep hKs hS hL _ Nm
    (fun i _ => hShift i) (fun i _ => (hMass i).summable)
    (fun i _ => (hMass i).tsum_eq.le) hRoot'.summable hRoot'.tsum_eq.le

end TiltedIsing.Impl.RG
