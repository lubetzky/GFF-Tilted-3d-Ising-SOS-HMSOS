-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedLabelSum
public import TiltedIsing.Impl.Reference.W4MarkedPiecesUniform
public import TiltedIsing.Impl.Reference.W4MarkedPlaneMassUniform
public import TiltedIsing.Impl.Reference.W4OutgoingDensityFloor
public import TiltedIsing.Impl.Reference.W4UniformChartBounds
public import TiltedIsing.Impl.Reference.W4MarkedB1Statements
import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit
import Mathlib.Tactic

/-! # The marked B1 on small members

The plane label sum of the raw marked seed (`markedUVRaw_hasSum_planeLabels`) needs three
analytic inputs: the finiteness of the shell-zero norms of the two pieces of the seed
(`markedUVRaw_pieces_normAt_lt_top_uniform`) and the summability of the total variations of the
order measures, proved here from the degree-priced plane mass of the UV orders
(`markedUVOrders_jointPlaneMass_degreePriced_uniform`) with the Steiner weight at least one.  Both
are chart-uniform on small couplings, and the outgoing density at depth zero is nonzero there
(`packet7W4_outgoingDensityFloor`), whence the combined plane seed rescaled by it is the raw
marked position seed, and `Packet7W4MarkedB1Small` follows. -/

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **Summability of the total variations of one order family.**  The degree-priced Steiner mass
of the orders (with `a = 1`) bounds the sum over the coupling orders of the total variations of the
order measures of a fixed degree and colour word. -/
theorem markedUVOrderMeasures_variation_tsum_lt_top (G : AdaptedInfraredCutoffData) (w : ℤˣ)
    (u : ℂ) (κ C : ℝ) (hκ : 0 ≤ κ)
    (hMass : (∑' r : ℕ, ENNReal.ofReal (‖u‖ ^ (r + 1)) *
        ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal ((1 : ℝ) ^ f) * ∑ β : Fin f → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight κ x ∂
              (markedUVOrders G w f hf.1 β (r + 1)).variation
        else 0) ≤ ENNReal.ofReal (C * ‖u‖))
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
    (∑' r : ℕ, (markedUVOrderMeasures G w u r f β).variation univ) < ⊤ := by
  classical
  let T (r : ℕ) : ℝ≥0∞ := ENNReal.ofReal (‖u‖ ^ (r + 1)) *
    ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
      ENNReal.ofReal ((1 : ℝ) ^ f) * ∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (markedUVOrders G w f hf.1 β (r + 1)).variation
    else 0
  have hper (r : ℕ) : (markedUVOrderMeasures G w u r f β).variation univ ≤
      ‖markedUVSeedSourceFactor G‖ₑ * T r := by
    have : Nonempty (Fin f ⊕ Fin 1) := ⟨Sum.inr 0⟩
    have h1 : (markedUVOrderMeasures G w u r f β).variation univ ≤
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(markedUVOrderMeasures G w u r f β).variation := by
      calc _ = ∫⁻ x, 1 ∂(markedUVOrderMeasures G w u r f β).variation := by simp
        _ ≤ _ := lintegral_mono (referencePlanar_steinerWeight_one_le κ hκ)
    refine h1.trans ?_
    rw [markedUVOrderMeasures_mass G w u r f hf β κ, enorm_mul, enorm_pow, ← ofReal_norm]
    simp only [ofReal_norm]
    have h2 : ∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (markedUVOrders G w f hf.1 β (r + 1)).variation ≤
        ∑' f' : ℕ, if hf' : 2 ≤ f' ∧ Even f' then
          ENNReal.ofReal ((1 : ℝ) ^ f') * ∑ β' : Fin f' → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight κ x ∂
              (markedUVOrders G w f' hf'.1 β' (r + 1)).variation
        else 0 := by
      refine le_trans ?_ (ENNReal.le_tsum f)
      simp only [dite_eq_left hf, one_pow, ENNReal.ofReal_one, one_mul]
      exact Finset.single_le_sum (f := fun β' : Fin f → Bool × Bool =>
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (markedUVOrders G w f hf.1 β' (r + 1)).variation) (fun _ _ => bot_le)
        (Finset.mem_univ β)
    have he : ‖u‖ₑ ^ (r + 1) = ENNReal.ofReal (‖u‖ ^ (r + 1)) := by
      rw [ENNReal.ofReal_pow (norm_nonneg u), ofReal_norm]
    rw [he]
    calc _ = ‖markedUVSeedSourceFactor G‖ₑ * (ENNReal.ofReal (‖u‖ ^ (r + 1)) *
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂
            (markedUVOrders G w f hf.1 β (r + 1)).variation) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)
  calc (∑' r : ℕ, (markedUVOrderMeasures G w u r f β).variation univ)
      ≤ ∑' r : ℕ, ‖markedUVSeedSourceFactor G‖ₑ * T r := ENNReal.tsum_le_tsum hper
    _ = ‖markedUVSeedSourceFactor G‖ₑ * ∑' r : ℕ, T r := ENNReal.tsum_mul_left
    _ ≤ ‖markedUVSeedSourceFactor G‖ₑ * ENNReal.ofReal (C * ‖u‖) := mul_le_mul' le_rfl hMass
    _ < ⊤ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top

/-- **Chart-uniform summability of the total variations of the order rows.**  There is one
coupling radius, depending only on the member, such that for every selected chart, both colours
(a fixed `w`), every degree and every colour word, the total variations of the raw marked position
order rows are summable over the coupling orders. -/
theorem markedUVOrders_totalMass_uniform (P : VacuumPacketOneMember W support s b) (w : ℤˣ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool),
        (∑' r : ℕ, (markedUVPositionSeed (packet7C3SelectedChart P i) g w 1
          (Sum.inr ⟨⟨f, hf⟩, r, β⟩)).variation univ) ≠ ⊤ := by
  classical
  let lo : ℝ := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg P.hb.le s.property.le)))
  let Kwidth : Set ℝ := Icc lo (1 / 2)
  have hKpos : Kwidth ⊆ Ioi 0 := fun _ hx => hlo.trans_le hx.1
  obtain ⟨κm, d, Cm, hκm, hd, hCm, hMass⟩ :=
    markedUVOrders_jointPlaneMass_degreePriced_uniform Kwidth isCompact_Icc hKpos w 1 le_rfl
  refine ⟨d * s.val ^ 2, mul_pos hd (pow_pos s.property 2), ?_⟩
  intro i g hg f hf β
  let G := packet7C3SelectedChart P i
  have hs0 : packet7InitialRadius G / 2 ∈ Icc lo (1 / 2) :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hdisc := packet7W4_selectedChart_discriminant_ge P i
  have hdiscPos : 0 < (packet7C3Parameters G).discriminant :=
    (pow_pos s.property 2).trans_le hdisc
  have hu : ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ d := by
    rw [norm_div, Complex.norm_of_nonneg hdiscPos.le, div_le_iff₀ hdiscPos]
    exact hg.le.trans (mul_le_mul_of_nonneg_left hdisc hd.le)
  have hMassG := hMass G hs0 (g / ((packet7C3Parameters G).discriminant : ℂ)) hu
  have h := markedUVOrderMeasures_variation_tsum_lt_top G w
    (g / ((packet7C3Parameters G).discriminant : ℂ)) (κm / 2) Cm (half_pos hκm).le hMassG f hf β
  have h' : (∑' r : ℕ, (markedUVPositionSeed G g w 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩)).variation univ) =
      ∑' r : ℕ, (markedUVOrderMeasures G w
        (g / ((packet7C3Parameters G).discriminant : ℂ)) r f β).variation univ :=
    tsum_congr fun r => by rw [markedUVPositionSeed_inr_eq]; rfl
  change (∑' r : ℕ, (markedUVPositionSeed G g w 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩)).variation univ) ≠ ⊤
  rw [h']
  exact h.ne

/-- **Marked B1 at one coupling, from the analytic inputs.**  If the outgoing density of depth
zero is nonzero, the two pieces of the raw marked seed have finite shell-zero norms and the total
variations of the order rows are summable, then the plane label sum of the sector-one combined
plane seed, rescaled by the outgoing density, represents the symbol of the raw marked seed
(`Packet7W4MarkedB1`). -/
theorem packet7W4MarkedB1_of_data (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hb₀ : packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 1 ≠ 0)
    (hbare : (markedUVRead (packet7C3SelectedChart P i)
      (markedUVBare (packet7C3SelectedChart P i) 1)).normAt 0 1
        (infraredScale (packet7C3SelectedChart P i).shell 0) < ⊤)
    (hord : (∑' r : ℕ, (markedUVRead (packet7C3SelectedChart P i)
      (markedUVOrderMeasures (packet7C3SelectedChart P i) 1
        (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)) r)).normAt 0 1
          (infraredScale (packet7C3SelectedChart P i).shell 0)) < ⊤)
    (hmass : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool),
      (∑' r : ℕ, (markedUVPositionSeed (packet7C3SelectedChart P i) g 1 1
        (Sum.inr ⟨⟨f, hf⟩, r, β⟩)).variation univ) ≠ ⊤) :
    Packet7W4MarkedB1 P i g := by
  unfold Packet7W4MarkedB1
  intro G B b₀ U
  unfold PlaneLeafSymbolInv
  intro d β p hp hcons
  have key := markedUVRaw_hasSum_planeLabels G g 1 hbare hord hmass d β p hp hcons
  have hfam (l : MarkedUVPositionIndex 1) : b₀ • U 1 l = markedUVPositionSeed G g 1 1 l := by
    change packet7C3ComplexOutgoingDensity G g 0 1 •
      ((packet7C3ComplexOutgoingDensity G g 0 1)⁻¹ • markedUVPositionSeed G g 1 1 l) = _
    rw [smul_smul, mul_inv_cancel₀ hb₀, one_smul]
  have hU : (fun l : MarkedUVPositionIndex 1 => (b₀ • U 1 l).map
      (fermionRestrict ((markedUVPositionLabels G 1).degree 1 l) 1)) =
      (fun l : MarkedUVPositionIndex 1 => (markedUVPositionSeed G g 1 1 l).map
        (fermionRestrict ((markedUVPositionLabels G 1).degree 1 l) 1)) :=
    funext fun l => by rw [hfam l]; rfl
  change HasSum (fun ℓ : MarkedUVPositionIndex 1 =>
    (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) *
      planeLabelTerm G ((markedUVPositionLabels G 1).degree 1)
        ((markedUVPositionLabels G 1).colors 1) ((markedUVPositionLabels G 1).directions 1)
        (fun l => (b₀ • U 1 l).map
          (fermionRestrict ((markedUVPositionLabels G 1).degree 1 l) 1)) (d + 2) ℓ β p)
    ((markedUVRaw G g 1).symbol (d + 1) β p)
  rw [hU]
  exact key

/-- **Marked B1 for small members** (`Packet7W4MarkedB1Small`): the marked analogue of
`packet7W4_B1_small`.  The shell-zero norms of the two pieces of the raw marked seed, the summable
total variations of the order rows and the nonvanishing of the outgoing density of depth zero are
chart-uniform on a disc of small couplings. -/
theorem packet7W4_markedB1_small (support : ℝ) : Packet7W4MarkedB1Small support := by
  refine ⟨1, one_pos, ?_⟩
  intro W s b P _
  obtain ⟨d₁, hd₁, h₁⟩ := markedUVRaw_pieces_normAt_lt_top_uniform P
  obtain ⟨d₂, hd₂, h₂⟩ := markedUVOrders_totalMass_uniform P 1
  obtain ⟨d₃, hfloor⟩ := packet7W4_outgoingDensityFloor P
  obtain ⟨-, hd₃, h₃⟩ := hfloor
  refine ⟨min d₃ (min (d₁ / 2) (d₂ / 2)), lt_min hd₃ (lt_min (half_pos hd₁) (half_pos hd₂)), ?_⟩
  intro i g hg
  have hg₃ : ‖g‖ ≤ d₃ := hg.trans (min_le_left _ _)
  have hg₁ : ‖g‖ < d₁ :=
    lt_of_le_of_lt (hg.trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hd₁)
  have hg₂ : ‖g‖ < d₂ :=
    lt_of_le_of_lt (hg.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hd₂)
  have hb₀ : packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 1 ≠ 0 := by
    have h := h₃ i g hg₃
    intro h0
    rw [h0, norm_zero] at h
    linarith
  obtain ⟨hbare, hord⟩ := h₁ 1 i g (mem_ball_zero_iff.mpr hg₁)
  exact packet7W4MarkedB1_of_data P i g hb₀ hbare hord (h₂ i g hg₂)

end TiltedIsing.Impl.Reference.Packet7R1
