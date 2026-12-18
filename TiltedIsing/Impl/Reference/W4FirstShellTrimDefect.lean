-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimLabel
public import TiltedIsing.Impl.Reference.W1Interface
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
public import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # The lattice trim defect at shell one

The label-sum bridge `planeLabelLoc_symbol_eq_of_trim_invariants` takes the lattice trim defect as
a premise. This file proves that premise for the normalized trim of an arbitrary kernel and
for the first shell of the selected `bulk`: with `V` the untrimmed output of the canonical
integration of `bulk 0`, `ζ = 1 + z 1` and `V'` the trim of `V.normalize ζ`, on the closed adapted
disc of radius `2 * infraredScale D.shell 1` at conserved momenta, the symbol of `V'` is
`ζ⁻¹ ^ ((d + 2) / 2)` times the symbol of `V` minus the same factor times the symbol of the
localized readout of `V`. The local symbol of the bridge is that last term.

The normalization of the local readout is the argument of
`localize_normalized_readout` (private in its module). -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG

/-- The localization of the readout commutes with the field normalization. -/
theorem packet7W4_localize_normalized_readout {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (s : ℝ) (ζ : ℂ) :
    JetKernel.localize p s ((K.normalize ζ).localReadout s) =
      (JetKernel.localize p s (K.localReadout s)).normalize ζ := by
  let L := K.localReadout s
  let L' := (K.normalize ζ).localReadout s
  have he := K.localReadout_normalize ζ s
  have hn (w : Fin 2) : L'.nu w = ζ⁻¹ * L.nu w :=
    congrFun (congrArg Prod.fst he) w
  have hh (w a : Fin 2) : L'.slope w a = ζ⁻¹ * L.slope w a :=
    congrFun (congrFun (congrArg (fun x : JetFlowLocalVector => x.2.1) he) w) a
  have hl : L'.quartic = ζ⁻¹ ^ 2 * L.quartic :=
    congrArg (fun x : JetFlowLocalVector => x.2.2) he
  change JetKernel.localize p s L' = (JetKernel.localize p s L).normalize ζ
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.localize, JetKernel.normalize, JetKernel.add, JetKernel.finSum,
    jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, hn, hh, hl, mul_add, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro w _
      split_ifs with h <;> first
      | exact (mul_zero _).symm
      | rfl
      | rw [show n / 2 = 1 by omega, pow_one]; ring
    · apply Finset.sum_congr rfl
      intro w _
      split_ifs with h <;> first
      | exact (mul_zero _).symm
      | rfl
      | rw [show n / 2 = 1 by omega, pow_one]; ring
  · split_ifs with h <;> first
    | exact (mul_zero _).symm
    | rfl
    | rw [show n / 2 = 2 by omega, mul_assoc]

/-- **Lattice trim defect (B2), generic form.**  For a kernel `V` whose normalization by `ζ` and
whose trim at depth `k` are finite on a common polydisc, the symbol of the trim of `V.normalize ζ`
at momenta of the closed adapted disc of radius `2 * infraredScale D.shell k` with infrared
reciprocal total momentum is `ζ⁻¹ ^ ((d + 2) / 2) * V.symbol - localSymbol`, where `localSymbol`
is `ζ⁻¹ ^ ((d + 2) / 2)` times the symbol of the localized readout of `V`.  This is the premise
`hLatticeTrim` of `planeLabelLoc_symbol_eq_of_trim_invariants`. -/
theorem packet7W4_latticeTrim_defect (D : AdaptedInfraredCutoffData) (k : ℕ)
    (V : JetKernel D.shell.p) (ζ : ℂ) {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hKN : (V.normalize ζ).FiniteAt κ ρ s)
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      ((V.normalize ζ).trim D.shell k).FiniteAt κ ρ s)
    (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (D.A (p i)) ≤ 2 * infraredScale D.shell k)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    ((V.normalize ζ).trim D.shell k).symbol (d + 1) β p =
      ζ⁻¹ ^ ((d + 2) / 2) * V.symbol (d + 1) β p -
        ζ⁻¹ ^ ((d + 2) / 2) * (JetKernel.localize D.shell.p (infraredScale D.shell k)
          (V.localReadout (infraredScale D.shell k))).symbol (d + 1) β p := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have hPhys : SourceRGPhysicalMomenta D k β p := by
    refine ⟨hp, ?_⟩
    rw [hcons]
    exact ⟨0, 0, by ext <;> simp⟩
  rw [criticalF54_trim_symbol_eq_sub_adapted D k hKN hκ hρ hs htrim d β p hPhys,
    packet7W4_localize_normalized_readout, JetKernel.symbol_normalize,
    JetKernel.symbol_normalize]

section Bulk

/-- The selected `bulk` at shell one is the prescribed local quartic plus the trim of the
normalized canonical integration output of `bulk` at shell zero, normalized by `1 + z 1`. -/
theorem packet7W4_bulk_one_eq (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ) :
    let z := packet7C3SelectedNativeRatios D g
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    letI : JetSamplingKernel := jetF54SamplingKernel D
    bulk D ν g 1 =
      (JetKernel.localize D.shell.p (infraredScale D.shell 1)
        (⟨0, 0, packet7C3ComplexQuartic D 1 g⟩ : JetLocalCoefficients)).add
      (((G.integration 0 (bulk D ν g 0)).normalize (1 + z 1)).trim D.shell 1) := rfl

/-- **Lattice trim defect at shell one (B2), on the selected `bulk`.**  Let `V` be the untrimmed
output of the canonical integration of `bulk` at shell zero, `ζ = 1 + z 1` the normalization at
shell one and `V'` the trim of `V.normalize ζ`, so that `bulk` at shell one is the local quartic
plus `V'`.  If `V.normalize ζ` and `V'` are finite at one polydisc, then on the closed adapted disc
of radius `2 * infraredScale D.shell 1` at conserved momenta the symbol of `V'` is
`ζ⁻¹ ^ ((d + 2) / 2)` times the symbol of `V` minus `ζ⁻¹ ^ ((d + 2) / 2)` times the symbol of the
localized readout of `V`; this is `hLatticeTrim` of `planeLabelLoc_symbol_eq_of_trim_invariants`
with `localSymbol` the last term. -/
theorem packet7W4_bulkOne_latticeTrim (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (g : ℂ) {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (D.A (p i)) ≤ 2 * infraredScale D.shell 1)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0) :
    let z := packet7C3SelectedNativeRatios D g
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let V := G.integration 0 (bulk D ν g 0)
    let ζ := 1 + z 1
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (V.normalize ζ).FiniteAt κ ρ s → ((V.normalize ζ).trim D.shell 1).FiniteAt κ ρ s →
    ((V.normalize ζ).trim D.shell 1).symbol (d + 1) β p =
      ζ⁻¹ ^ ((d + 2) / 2) * V.symbol (d + 1) β p -
        ζ⁻¹ ^ ((d + 2) / 2) * (JetKernel.localize D.shell.p (infraredScale D.shell 1)
          (V.localReadout (infraredScale D.shell 1))).symbol (d + 1) β p := by
  intro z G V ζ hKN htrim
  exact packet7W4_latticeTrim_defect D 1 V ζ hκ hρ hs hKN htrim d β p hp hcons

end Bulk

end TiltedIsing.Impl.Reference.Packet7R1
