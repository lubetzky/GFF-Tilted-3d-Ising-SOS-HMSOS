-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedCarryReadout
public import TiltedIsing.Impl.RG.WardRootedDecomposition
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

private theorem hasSum_sumElim_ward {I J : Type} {f : I → ℂ} {g : J → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (Sum.elim f g) (a+b) :=
  HasSum.sum (f := Sum.elim f g) hf hg

/-- Add rooted coefficients by adjoining the two countable families.
Their variations can be charged separately before the readout. -/
theorem rootedWardRepresented_add (D : AdaptedInfraredCutoffData) (L : ℝ)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (j : ℕ) {x y : Field D L}
    {a b : ℝ≥0∞} (hx : RootedWardRepresented D L hT κ ρ j x a)
    (hy : RootedWardRepresented D L hT κ ρ j y b) :
    RootedWardRepresented D L hT κ ρ j (x+y) (a+b) := by
  obtain ⟨hx, I, U, hI, hUr, hUm⟩ := hx
  obtain ⟨hy, J, V, hJ, hVr, hVm⟩ := hy
  letI : Countable I := hI
  letI : Countable J := hJ
  refine ⟨by rw [map_add, hx, hy, add_zero], I ⊕ J, Sum.elim U V, inferInstance, ?_, ?_⟩
  · intro u
    rw [map_add, map_add]
    refine (hasSum_sumElim_ward (hUr u) (hVr u)).congr_fun ?_
    intro k
    cases k <;> rfl
  · rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact add_le_add hUm hVm

private theorem RootedWardRepresented.mono {D : AdaptedInfraredCutoffData} {L κ ρ : ℝ}
    {hT : 0 < (packet7InitialRadius D / 2)*L} {j : ℕ} {x : Field D L} {a b : ℝ≥0∞}
    (hx : RootedWardRepresented D L hT κ ρ j x a) (hab : a ≤ b) :
    RootedWardRepresented D L hT κ ρ j x b := by
  obtain ⟨hScalar, I, U, hI, hRead, hMass⟩ := hx
  exact ⟨hScalar, I, U, hI, hRead, hMass.trans hab⟩

/-- Ordinary guards on the fixed native run at one receiving depth.
The retained checks use the ordinary weight of each neighboring
depth, independently of any rooted insertion or source profile. -/
def RootedWardShellGuards (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ) : Prop :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
  let r := nativeStepRatio D g j
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (r * Complex.I * P.sqrtDisc, -r * ((w : ℤ) : ℂ) * P.sqrtDisc))
  ‖r‖ ≤ 1/201 ∧ scalarPart (V j L) = 0 ∧
    (∀ u : Finset (Fin (4 * irDim c L)), ¬ Even u.card → (basis _).repr (V j L - K) u = 0) ∧
    nativeReceivingVacuum D g L j ≠ 0 ∧
    (∀ k ∈ ({j,j+1} : Finset ℕ), scalarPart (packet7C3IntegrateMarks
      (packet7C3RetainedCovariance D L k) (V k L) (0,0,0)).ordinary ≠ 0)

/-- The rooted point-shell estimate follows once the remaining contracted
rows, scalar emissions and fresh merger fit their shell reserves on a
guarded finite run. The uncontracted carry and the final empty mask
are accounted for by the proved rooted representations. -/
theorem pointShellDecay_of_rootedEstimates
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L)
    [hT : Fact (0 < (packet7InitialRadius D / 2)*L)]
    (κ ρ ε : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρε : ρ ≤ ε⁻¹)
    (H N : ℕ) (hHN : H ≤ N)
    (hcut : L / (2 : ℝ)^N ≤ Real.pi / (2*packet7InitialRadius D))
    (hGuard : ∀ j < N, RootedWardShellGuards D g L j) :
    let R := RootedWardRepresented D L hT.out κ ρ
    let Q := ENNReal.ofReal q
    (∀ j < N, ∀ x a, R j x a →
      ∃ b c, R (j+1) (nativeSelfContraction D g L j x) b ∧
        R (j+1) (nativeInteractionInsertion D g L j x) c ∧
        ENNReal.ofReal (2/3) * a + (b+c) ≤ Q*a ∧
        ‖scalarPart (read D g L false j 0 0 x)‖ₑ + Q*a ≤ a) →
    (∀ j < N, ∀ x a y b, R j x a → R j y b →
      ∃ c, R (j+1) (advance D g L j x y 0) c ∧
        ‖scalarPart (read D g L false j x y 0)‖ₑ + (c + (Q*a)*(Q*b)) ≤ a*b) →
    PointShellDecay D g L κ ε H := by
  intro R Q hContract hJoin
  refine ⟨N, hHN, R, ?_, ?_⟩
  · refine ⟨fun j _ => rootedWardRepresented_zero D L hT.out κ ρ j, ?_, hJoin, ?_, ?_, ?_⟩
    · intro j hj x a hx
      obtain ⟨hr, -, -, hW, -⟩ := hGuard j hj
      have hd : ‖nativeDivisor D g j - 1‖ ≤ 1/4 := by
        rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
        exact hr.trans (by norm_num)
      obtain ⟨b, c, hb, hc, hTotal, hEmit⟩ := hContract j hj x a hx
      have hCarry := rootedWardRepresented_carry D g L hT.out κ ρ hκ hρ.le j hd x a hx
      have hRest := rootedWardRepresented_add D L hT.out κ ρ (j+1) hb hc
      refine ⟨?_, hEmit⟩
      rw [nativeReceivingTransfer_eq_carry_add_contractions D g L j x hW]
      exact (rootedWardRepresented_add D L hT.out κ ρ (j+1) hCarry hRest).mono hTotal
    · intro x a hx
      have h0 := rootedWardRepresented_zero D L hT.out κ ρ N
      rw [(rootedWardRepresented_last D g L hL hT.out κ ρ N hcut 0 0 x 0 0 a h0 h0 hx).1,
        enorm_zero]
      exact zero_le
    · intro x a y b hx hy
      have h0 := rootedWardRepresented_zero D L hT.out κ ρ N
      rw [(rootedWardRepresented_last D g L hL hT.out κ ρ N hcut x y 0 a b 0 hx hy h0).2,
        enorm_zero]
      exact zero_le
    · intro j hj x a y b z c hx hy hz
      obtain ⟨hr, hV, hEven, hW, hRet⟩ := hGuard j hj
      exact rootedWardRepresented_decompose D g L hL hT.out κ ρ j x y z a b c hx hy hz
        (hr.trans_lt (by norm_num)) hV hEven hW hRet
  · intro m hm _ f hf β y
    exact rootedWardRepresented_point D L hT.out κ ρ ε hρ.le hρε (by omega) hf.2 (by omega) β y

end TiltedIsing.Impl.RG.Weak51.WardMerger
