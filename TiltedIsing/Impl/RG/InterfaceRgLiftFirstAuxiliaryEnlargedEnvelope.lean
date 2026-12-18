-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargedPolynomial
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRawEnvelope
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryPatternTransport
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryAllSectors

/-! # Absolute weights of a single final lift-first overlap group -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal Topology

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Contact" => U.family.Plaquette (some s)
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

noncomputable section

/-- The marked absolute envelope uses exactly the coefficient's final
overlap-group fiber, with the absolute product of its signed activities. -/
def auxiliaryLiftFirstEnlargedAbsoluteEnvelope (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (P : Finset Contact) : ℝ≥0∞ :=
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset Contact := fun g => G.pattern g.val
  let window : Atom → Finset Contact := fun g => auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g.val
  ∑' B : SummandFiber base window P, ENNReal.ofReal |∏ g ∈ B.val, G.weight g.val|

/-- Every exact enlarged summand contributes to the finite-window absolute
sum of actual gas configurations. This preserves internal marks and their
multiplicities (bound (3)). -/
theorem auxiliaryLiftFirstEnlargedAbsoluteEnvelope_le_window
    (hS : AuxiliarySectorVerticalActive S₀) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (P : Finset Contact) :
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    auxiliaryLiftFirstEnlargedAbsoluteEnvelope U s t β L hL R hR P ≤
      ∑' g : G.Config, if G.pattern g ⊆ P then G.absWeight g else 0 := by
  intro G
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset Contact := fun g => G.pattern g.val
  let window : Atom → Finset Contact := fun g => auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g.val
  let e := (auxiliaryLiftFirstBaseFamilyEquiv U s hS t).symm.trans
    (markedGasFamilyEquiv G.ov G.ov_symm)
  let image (B : SummandFiber base window P) : G.Config := e ⟨B.val, B.2.1.2.1⟩
  have hi : Function.Injective image := by
    intro B D he
    have hf := congrArg (fun b : {B : Finset Atom // Compatible base B} => b.val) (e.injective he)
    exact Subtype.ext hf
  let w (g : G.Config) := if G.pattern g ⊆ P then G.absWeight g else 0
  have hread (B : SummandFiber base window P) :
      ENNReal.ofReal |∏ g ∈ B.val, G.weight g.val| = w (image B) := by
    let F := (auxiliaryLiftFirstBaseFamilyEquiv U s hS t).symm ⟨B.val, B.2.1.2.1⟩
    have himage : image B = familyConfig F.val := rfl
    have hsub : G.pattern (familyConfig F.val) ⊆ P := by
      intro q hq
      obtain ⟨x, hx, hqx⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨g, hg, hxg⟩ := exists_member_of_mem_support hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hg
      have hraw : q ∈ G.pattern a.val := Finset.mem_biUnion.mpr ⟨x, hxg, hqx⟩
      have hw : q ∈ window a :=
        (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β a.val L hL R hR).choose_spec.1 hraw
      rw [← B.2.2]
      exact Finset.mem_biUnion.mpr ⟨a, ha, hw⟩
    change _ = if G.pattern (image B) ⊆ P then G.absWeight (image B) else 0
    rw [himage, ite_eq_left hsub, GasData.absWeight,
      familyConfig_prod G.ov G.weight (fun _ _ h => GasData.weight_add h) G.weight_zero F.val F.2]
    change _ = ENNReal.ofReal |∏ g ∈ B.val.map (Function.Embedding.subtype _), G.weight g|
    rw [Finset.prod_map]
    rfl
  change (∑' B : SummandFiber base window P, ENNReal.ofReal |∏ g ∈ B.val, G.weight g.val|) ≤ ∑' g, w g
  simp_rw [hread]
  exact ENNReal.tsum_comp_le_tsum_of_injective hi w

/-- The exact enlarged marked summand envelope satisfies the finite-window
form of bound (3), with constants uniform in the auxiliary period map. -/
theorem auxiliaryLiftFirstEnlargedAbsoluteEnvelope_absBudget {C₀ : ℕ}
    (V : InterfacePerturbation C₀) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ≥ t₀, ∀ (w : V.family.Sector)
      (hS : AuxiliarySectorVerticalActive (V.sectorEquiv w))
      (W : Finset (CylOrientedFace (auxiliaryPeriodMap (V.sectorEquiv w)))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap (V.sectorEquiv w)) ''
        orientedReferenceFaces (auxiliaryReference (V.sectorEquiv w)) →
      ∀ (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
        (P : Finset (V.family.Plaquette (some w))),
        P ⊆ auxiliaryWindowContactFaces V w W →
        auxiliaryLiftFirstEnlargedAbsoluteEnvelope V w t β L hL R hR P ≤
          ENNReal.ofReal (Real.exp ((3 * (V.normC * Real.exp (-V.normc * t)) +
            C * Real.exp (-c * (t - V.normC * Real.exp (-V.normc * t)))) * (W.card : ℝ))) := by
  obtain ⟨C, c, t₀, hC, hc, hBudget⟩ := interfaceLiftFirstAuxiliaryMarkedAllSectors_absBudget V
  refine ⟨C, c, t₀, hC, hc, ?_⟩
  intro t ht w hS W hW β L hL R hR P hP
  let G := auxiliaryLiftFirstNormalizedGasData V w t
  refine (auxiliaryLiftFirstEnlargedAbsoluteEnvelope_le_window V w hS t β L hL R hR P).trans ?_
  have he := auxiliaryLiftFirstGasWindowAbsSum_eq V w t hS W hW
  refine le_trans ?_ (he.le.trans (hBudget t ht w W hW))
  apply ENNReal.tsum_le_tsum
  intro g
  by_cases h : G.pattern g ⊆ P
  · exact le_of_eq ((ite_eq_left h).trans (ite_eq_left (h.trans hP)).symm)
  · rw [ite_eq_right h]
    exact bot_le

/-- Enlarged marked coefficients inherit the vanishing absolute rate
from the all-sector window estimate (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstEnlargedAbsoluteEnvelope_vanishingRate {C₀ : ℕ}
    (V : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (w : V.family.Sector)
        (hS : AuxiliarySectorVerticalActive (V.sectorEquiv w))
        (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
        (P : Finset (V.family.Plaquette (some w))),
        P ⊆ interfacePerturbedContactFaces V w (auxiliaryReference (V.sectorEquiv w)) →
        auxiliaryLiftFirstEnlargedAbsoluteEnvelope V w β β L hL R hR P ≤
          ENNReal.ofReal (Real.exp (η β * (P.card : ℝ))) := by
  obtain ⟨η, hη, hone⟩ := auxiliaryLiftFirstGasWindowAbsSum_vanishingRate V
  refine ⟨η, hη, ?_⟩
  filter_upwards [hone] with β hβ
  intro w hS L hL R hR P hP
  exact (auxiliaryLiftFirstEnlargedAbsoluteEnvelope_le_window V w hS β β L hL R hR P).trans
    (hβ w hS P hP)

end
end TiltedIsing.Impl.RG
