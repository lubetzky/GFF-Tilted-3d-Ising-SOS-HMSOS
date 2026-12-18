-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1Interface
public import TiltedIsing.Impl.RG.JetKernelTreeMarkedReadout
public import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import Mathlib.Tactic

/-! # Coefficient summability for one differentiated integration step -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem jetKernel_normalize_one {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

private noncomputable def markedUnitSlot (t : ℕ) (i v : Fin (t + 2)) :
    JetKernelTreeMarkedSlotIndex Unit Unit i v := by
  unfold JetKernelTreeMarkedSlotIndex
  split <;> exact ()

private noncomputable def markedIndexToTree {p : Fin 2 → ℝ × ℝ}
    (A : JetKernelIntegration p) (k : ℕ) : MarkIx A k →
      JetKernelTreeMarkedRootIndex A k Unit Unit
  | .inl a => .inl (a, ())
  | .inr ⟨t, a, i⟩ =>
      .inr ⟨t, i, a, fun v => markedUnitSlot t i v⟩

private theorem markedIndexToTree_injective {p : Fin 2 → ℝ × ℝ}
    (A : JetKernelIntegration p) (k : ℕ) :
    Function.Injective (markedIndexToTree A k) := by
  intro x y hxy
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      cases Sum.inl.inj hxy
      rfl
    | inr z => cases hxy
  | inr x' =>
    cases x' with
    | mk t x'' =>
      cases x'' with
      | mk a i =>
        cases y with
        | inl b => cases hxy
        | inr y' =>
          cases y' with
          | mk t' y'' =>
            cases y'' with
            | mk a' i' =>
              cases Sum.inr.inj hxy
              rfl

private theorem markedTerm_eq_markedRootTerm {p : Fin 2 → ℝ × ℝ}
    (A : JetKernelIntegration p) (k : ℕ) (V J : JetKernel p)
    (i : MarkIx A k) :
    markedTerm A k V J i =
      jetKernelTreeMarkedRootTerm A k (fun _ : Unit => V) (fun _ : Unit => J) 1
        (markedIndexToTree A k i) := by
  cases i with
  | inl a =>
      change A.self k a J = (A.self k a J).normalize 1
      exact (jetKernel_normalize_one _).symm
  | inr z =>
      rcases z with ⟨t, a, i⟩
      have hslots :
          (fun v : Fin (t + 2) =>
            jetKernelTreeMarkedSlot (fun _ : Unit => V) (fun _ : Unit => J)
              i v (markedUnitSlot t i v)) =
          (fun v => if v = i then J else V) := by
        funext v
        by_cases hv : v = i
        · subst v
          simp [jetKernelTreeMarkedSlot]
        · simp [jetKernelTreeMarkedSlot, hv]
      change (A.branching k (t + 2) a (fun v => if v = i then J else V)).smul
          ((Nat.factorial (t + 2) : ℂ)⁻¹) =
        ((A.branching k (t + 2) a
          (fun v => jetKernelTreeMarkedSlot (fun _ : Unit => V) (fun _ : Unit => J)
            i v (markedUnitSlot t i v))).smul
          ((Nat.factorial (t + 2) : ℂ)⁻¹)).normalize 1
      rw [hslots, jetKernel_normalize_one]

/-- The selected source shell's integrated Gram and line bounds supply the
one-step estimate used by the marked coefficient argument. -/
theorem packet7W1_oneStepEstimate_of_sourceRGShellBounds
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (k : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hρ : 0 < ρ)
    (hShell : SourceRGShellBounds D k κ c₁ cΓ (shells k)) :
    (sourceRGIntegration D shells).OneStepEstimate k κ ρ (infraredScale D.shell k)
      c₁ cΓ jetKernelOneStepSelfConstant 0 1 := by
  rcases hShell.1.2 with ⟨S⟩
  letI instNormedGroup := S.normedGroup
  letI instInnerSpace := S.innerSpace
  have h := S.oneStepEstimate ρ 0 1 hρ (by norm_num)
  unfold JetKernelIntegration.OneStepEstimate sourceRGIntegration
  simpa only [jetKernelCanonicalIntegration, sourceRGShellPairing] using h

/-- A one-step bound makes the actual self and distinguished-slot
coefficient family absolutely summable. The two input masses are the actual
ordinary input and normalized marked endpoint supplied to that step. -/
theorem markedTerm_coefficient_summable_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (A : JetKernelIntegration p) (k : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ)
    (hA : A.OneStepEstimate k κ ρ s c₁ cΓ Cs ε 1)
    (hε : 0 ≤ ε)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (V J : JetKernel p) (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hCs : 0 ≤ Cs)
    (hV : (∑' _ : Unit, V.normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hJ : (∑' _ : Unit, J.normAt κ ρ s) ≤ ENNReal.ofReal m)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (n : ℕ) (a : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :
    Summable (fun i : MarkIx A k => (markedTerm A k V J i).value n a y) := by
  let R := jetKernelTreeMarkedRootTerm A k (fun _ : Unit => V)
    (fun _ : Unit => J) (1 : ℂ)
  have hRoot : (∑' t, (R t).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 +
        4 * (c₁ / cΓ) * x) * m) := by
    simpa only [R, tsum_fintype, one_mul] using
      (jetKernelTreeMarkedRootTerm_sum_pretrimNorm_le A k κ ρ s c₁ cΓ Cs ε 1
        hA (by simpa using hε) hreserve (fun _ : Unit => V) (fun _ : Unit => J) x m hx hm hCs
        (by simpa using hV) (by simpa using hJ) hlam hsmall)
  have hRootFinite : (∑' t, (R t).pretrimNorm κ ρ s) < ⊤ :=
    lt_of_le_of_lt hRoot ENNReal.ofReal_lt_top
  have hNorm : (∑' t, (R t).normAt κ ρ (s / 2)) < ⊤ :=
    jetKernelTree_sum_normAt_half_lt_top_of_pretrim R κ ρ s hκ hs.le hRootFinite
  have hCoeff (N : ℕ) (b : Fin N → JetLeg) (z : Fin N → ℤ × ℤ) :
      Summable (fun t => (R t).value N b z) :=
    jetKernelTree_coefficient_summable_all R κ ρ (s / 2) hρ (by positivity) hNorm N b z
  have hComp := (hCoeff n a y).comp_injective (markedIndexToTree_injective A k)
  apply hComp.congr
  intro i
  exact congrArg (fun Q : JetKernel p => Q.value n a y)
    (markedTerm_eq_markedRootTerm A k V J i).symm

/-- The actual W1 differentiated family has coefficient summability on a
prefix whenever its selected one-step estimate and the actual ordinary and
marked input masses hold at every scale in that prefix. -/
theorem markedSums_of_actualStepBounds
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (κ ρ c₁ cΓ Cs ε : ℝ)
    (hε : 0 ≤ ε)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCs : 0 ≤ Cs)
    (x m : ℕ → ℝ) (hx : ∀ k < Nat.succ j, 0 ≤ x k ∧ 0 ≤ m k)
    (hlam : 0 ≤ c₁ / cΓ)
    (hA : ∀ k < Nat.succ j,
      (sourceRGIntegration G
        (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)).OneStepEstimate
          k κ ρ (infraredScale G.shell k) c₁ cΓ Cs ε 1)
    (hV : ∀ k < Nat.succ j,
      (∑' _ : Unit, (bulk G ν g k).normAt κ ρ (infraredScale G.shell k)) ≤
        ENNReal.ofReal (x k))
    (hM : ∀ k < Nat.succ j,
      (∑' _ : Unit,
        ((markedFlow G ν S g w k).normalize (nativeDivisor G g k)).normAt
          κ ρ (infraredScale G.shell k)) ≤ ENNReal.ofReal (m k))
    (hsmall : ∀ k < Nat.succ j, (c₁ / cΓ) * x k ≤ 1) :
    MarkedSums G ν S g w j := by
  unfold MarkedSums
  intro k hk
  dsimp only
  let A := sourceRGIntegration G
    (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)
  let V := bulk G ν g k
  let J := (markedFlow G ν S g w k).normalize (nativeDivisor G g k)
  have hs : 0 < infraredScale G.shell k :=
    div_pos G.shell.dStar.property (by positivity)
  intro n a y
  exact markedTerm_coefficient_summable_of_oneStepNormEstimate
    A k κ ρ (infraredScale G.shell k) c₁ cΓ Cs ε (hA k hk) hε hreserve hκ hρ hs
    V J (x k) (m k) (hx k hk).1 (hx k hk).2 hCs (hV k hk) (hM k hk)
    hlam (hsmall k hk) n a y

/-- Source shell controls discharge the one-step part of the marked-row
criterion; only the actual ordinary and marked input masses remain. -/
theorem markedSums_of_selectedSourceShellBounds_and_actualInputMasses
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (κ ρ c₁ cΓ : ℝ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x m : ℕ → ℝ) (hx : ∀ k < Nat.succ j, 0 ≤ x k ∧ 0 ≤ m k)
    (hlam : 0 ≤ c₁ / cΓ)
    (hShell : ∀ k < Nat.succ j,
      SourceRGShellBounds G k κ c₁ cΓ
        (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true k))
    (hV : ∀ k < Nat.succ j,
      (∑' _ : Unit, (bulk G ν g k).normAt κ ρ (infraredScale G.shell k)) ≤
        ENNReal.ofReal (x k))
    (hM : ∀ k < Nat.succ j,
      (∑' _ : Unit,
        ((markedFlow G ν S g w k).normalize (nativeDivisor G g k)).normAt
          κ ρ (infraredScale G.shell k)) ≤ ENNReal.ofReal (m k))
    (hsmall : ∀ k < Nat.succ j, (c₁ / cΓ) * x k ≤ 1) :
    MarkedSums G ν S g w j := by
  let Cs : ℝ := jetKernelOneStepSelfConstant
  have hCs : 0 ≤ Cs := by
    dsimp [Cs]
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  apply markedSums_of_actualStepBounds G ν S g w j κ ρ c₁ cΓ Cs 0
    (by norm_num) hreserve hκ hρ hCs x m hx hlam ?_ hV hM hsmall
  intro k hk
  exact packet7W1_oneStepEstimate_of_sourceRGShellBounds G
    (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true) k hρ
    (hShell k hk)

end TiltedIsing.Impl.Reference.Packet7R1
