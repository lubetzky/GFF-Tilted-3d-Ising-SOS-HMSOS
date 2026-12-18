-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVGroupedMass

/-! # The common degree bound on grouped marked UV words -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A single UV seed bound pays for all positive even field degrees of
the grouped marked words. This is a bound on the same setwise groups
that have the signed transfer read at every test coordinate. -/
theorem finiteWindowMarkedUV_groupedMass_of_jointSeed
    (w : Window) (g : ℝ) (top : NativeUVC3TopDilation) (N : ℕ)
    {m : ℕ} (B : Fin m → ℤˣ → ℂ) (κ ρ d : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hd : 1 ≤ d)
    (γ σ K A : ℝ≥0∞) (hσ : σ ≠ 0) (hK : K < ⊤) (hA : A < ⊤)
    (hz : ‖(1 + zAt w g 0)⁻¹‖ ≤ d) :
    let P := packet7C3Parameters w.D
    let s := packet7InitialRadius w.D / 2
    let T := s*w.L
    let hs : 0 < s := packet7InitialRadius_half_pos w.D
    let hT : 0 < T := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < (1:ℝ)*T) := ⟨by simpa using hT⟩
    let mass := nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ (ρ*d)
    let F := {f : ℕ // Even f ∧ 0 < f}
    let row (f : F) (β : Fin f.val → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
      finiteWindowMarkedUVRow w g top N f.property.2 B β i.1 i.2
    ‖(g : ℂ) / P.discriminant‖ₑ ≤ γ →
    (∀ ω : Fin m → ℤˣ, ‖(m.factorial : ℂ) *
      (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
      ∏ i, B i (ω i)‖ₑ ≤ K) →
    referenceUV_uvJointMass γ σ mass ≤ A →
    ∃ V : ∀ f : F, (Fin f.val → Bool × Bool) → VM f.val m,
      (∀ f β E, MeasurableSet E → HasSum (fun i => row f β i E) (V f β E)) ∧
      (∀ f (q : Fin m → ℤ × ℤ)
        (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))),
        HasSum (fun r : ℕ => ∑ ω, ∑ β, (basis _).coord u
          (finiteWindowTransferWord w β (fun _ => []) q (row f β (r,ω))))
          (∑ β, (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q (V f β)))) ∧
      ∑' f : F, ∑ β, nativeJetMass T κ ρ 1 1 (fun _ => []) (V f β) ≤
        K * (∑' f : ℕ, ∑' r : ℕ, ‖(g : ℂ) / P.discriminant‖ₑ ^ r * mass r m f) := by
  classical
  intro P s T hs hT _ _ mass F row hg hCal hJoint
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < (1:ℝ)*T) := ⟨by simpa using hT⟩
  let a := ‖(g : ℂ) / P.discriminant‖ₑ
  let M (f : ℕ) := ∑' r : ℕ, a ^ r * mass r m f
  have hTotal : (∑' f, M f) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right
      ((finitePreparedSeed_evaluatedSlice_le_of_jointDegree hJoint hg m).trans_lt hA).ne
      (pow_ne_zero m hσ)
  have hDegree (f : F) :
      ∃ V : (Fin f.val → Bool × Bool) → VM f.val m,
        (∀ β, (V β).variation ≤ Measure.sum fun i => (row f β i).variation) ∧
        (∀ β E, MeasurableSet E → HasSum (fun i => row f β i E) (V β E)) ∧
        ∀ (q : Fin m → ℤ × ℤ)
          (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))),
          HasSum (fun r : ℕ => ∑ ω, ∑ β, (basis _).coord u
            (finiteWindowTransferWord w β (fun _ => []) q (row f β (r,ω))))
            (∑ β, (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q (V β))) :=
    finiteWindowTransferUV_groupedMarkedWords_of_mass w g top N f.property.2 B
      (finiteWindowMarkedUV_groupedVariation_of_seedMass w g top N f.property.1 f.property.2 B
        κ ρ d hκ hρ hd K hK hz hCal ((ENNReal.le_tsum f.val).trans_lt hTotal))
  choose V hVar hSigned hRead using hDegree
  refine ⟨V, hSigned, hRead, ?_⟩
  have hRow (f : F) (β : Fin f.val → Bool × Bool) :
      nativeJetMass T κ ρ 1 1 (fun _ => []) (V f β) ≤
        ∑' i, nativeJetMass T κ ρ 1 1 (fun _ => []) (row f β i) := by
    unfold nativeJetMass
    rw [ENNReal.tsum_mul_left, ← lintegral_sum_measure]
    exact mul_le_mul' le_rfl (lintegral_mono' (hVar f β) le_rfl)
  have hPerDegree (f : F) :
      (∑ β, nativeJetMass T κ ρ 1 1 (fun _ => []) (V f β)) ≤ K * M f := by
    refine (Finset.sum_le_sum fun β _ => hRow f β).trans ?_
    simp_rw [ENNReal.tsum_prod', tsum_fintype]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    dsimp only [M]
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro r
    rw [Finset.sum_comm]
    exact finiteWindowMarkedUV_orderMass_le_of_seedMass w g top N f.property.1 f.property.2
      B κ ρ d hρ.le hd K hz r hCal
  change (∑' f : F, ∑ β, nativeJetMass T κ ρ 1 1 (fun _ => []) (V f β)) ≤ K * (∑' f, M f)
  rw [← ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_le_tsum hPerDegree).trans
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun f => K * M f))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
