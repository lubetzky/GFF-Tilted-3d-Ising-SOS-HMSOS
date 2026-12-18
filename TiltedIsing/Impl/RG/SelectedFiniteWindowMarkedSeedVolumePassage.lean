-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVGrouped
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSeedVolumePassage
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits

/-! # The calibrated marked seed through cutoff and volume -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- A marked UV row on the selected top carrier has the same signed
cutoff and physical-period limit, with the density calibration and the
ordered mark allocation kept in its scalar factor. -/
theorem finiteWindowMarkedUVRow_cutoff_then_volume
    (D : AdaptedInfraredCutoffData) (g : ℝ) :
    let s := packet7InitialRadius D / 2
    let Side := {L : ℝ // max 1 s⁻¹ ≤ L}
    let l : Filter Side := atTop
    let w (L : Side) (N : ℕ) : Window :=
      ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
    let a (L : Side) (N : ℕ) := zAt (w L N) g 0
    ∃ (k : ℤ), (2 : ℝ)^k ≤ s ∧ ∃ (top : NativeUVC3TopDilation),
      (∀ (L : ℝ), 0 < L → ∀ (M : ℕ) (n : ℤ × ℤ),
        (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
          nativeUVC3TopCutoff (s*L) top M n) ∧
      ∀ {f m : ℕ} (hf : 2 ≤ f), 0 < m →
        ∀ (B : Fin m → ℤˣ → ℂ) (β : Fin f → Bool × Bool) (r : ℕ) (ω : Fin m → ℤˣ)
          (Z : Side → ℂ) (z : ℂ), 1+z ≠ 0 → Tendsto Z l (𝓝 z) →
          ∃ (U : Side → VM f m) (V : VM f m),
            IsFiniteMeasure V.variation ∧
            (∀ L : Side, 1+Z L ≠ 0 → Tendsto (a L) atTop (𝓝 (Z L)) →
              IsFiniteMeasure (U L).variation ∧
              Tendsto (fun N => VectorMeasure.etvDist
                (finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat
                  (zero_lt_two.trans_le hf) B β r ω) (U L)) atTop (𝓝 0)) ∧
            Tendsto (fun L => VectorMeasure.etvDist (U L) V) l (𝓝 0) := by
  classical
  intro s Side l w a
  obtain ⟨hs,k,hk,top,hTop⟩ := packet7C3_selectedTopCarrier D
  refine ⟨k,hk,top,hTop,?_⟩
  intro f m hf hm B β r ω Z z hz hZ
  let P := packet7C3Parameters D
  let pin : Slots f m := .inl ⟨0,zero_lt_two.trans_le hf⟩
  letI : Nonempty (Slots f m) := ⟨pin⟩
  let χ (i : Fin m) := decide (ω i = 1)
  let K : Set ℝ := {s}
  have hpos : K ⊆ Ioi 0 := fun x hx => (mem_singleton_iff.mp hx).symm ▸ hs
  let u : K := ⟨s, mem_singleton s⟩
  let ε : ℝ := (64*(1+Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ,hκ,γ,hγ,H⟩ := nativeUVC3Top_planeDiagonal_on_compact K isCompact_singleton
    hpos ε hε hsmall top
  obtain ⟨U,V,A,hA,hCut,hVol,_⟩ := H f m hf χ β pin
  let base := max 1 s⁻¹
  have hL : Tendsto (Subtype.val : Side → ℝ) l atTop := by
    rw [show l = comap (Subtype.val : Side → ℝ) atTop from atTop_Ici_eq base]
    exact tendsto_comap
  let T (L : Side) : Ici (1 : ℝ) := ⟨s*L.val, by
    rw [mul_comm]
    apply (div_le_iff₀ hs).mp
    simpa only [one_div] using (le_max_right _ _).trans L.property⟩
  have hT : Tendsto T l atTop := by
    rw [atTop_Ici_eq]
    exact tendsto_comap_iff.mpr (hL.const_mul_atTop hs)
  let d := (ENNReal.ofReal γ)^r
  have hd : d ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
  have hdt : d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let Y (L : Ici (1 : ℝ)) (N : ℕ) :=
    let hL : 0 < L.val := zero_lt_one.trans_le L.property
    letI : Fact (0 < L.val) := ⟨hL⟩
    nativeUVC3TopCoefficient L.val s hL hs top 0 N r χ β pin
  have hBareCut (L : Ici (1 : ℝ)) :
      Tendsto (fun N => VectorMeasure.etvDist (Y L N) (U u L r)) atTop (𝓝 0) := by
    letI : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
    have hBound (N : ℕ) :
        d * VectorMeasure.etvDist (Y L N) (U u L r) ≤ A*(3/4 : ℝ≥0∞)^N := by
      rw [VectorMeasure.etvDist_comm]
      refine (mul_le_mul' le_rfl (show (U u L r - Y L N).variation univ ≤
        ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L.val ∘ x)
          ∂(U u L r - Y L N).variation by
        rw [← lintegral_one]
        exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _)).trans ?_
      exact (ENNReal.le_tsum r).trans (hCut u L top N)
    have hPow : Tendsto (fun N : ℕ => (d⁻¹*A)*(3/4 : ℝ≥0∞)^N) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num [ENNReal.div_lt_iff] : (3/4 : ℝ≥0∞) < 1))
        (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) hA))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hPow
      (fun _ => bot_le) fun N => ?_
    have h := mul_le_mul' (le_refl (a := d⁻¹)) (hBound N)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hd hdt, one_mul, ← mul_assoc] at h
  have hBareVol : Tendsto (fun L : Ici (1 : ℝ) => VectorMeasure.etvDist (U u L r) (V u r))
      atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun η hη =>
      (hVol r η hη).mono fun L hL => hL u
  have hFin (L : Ici (1 : ℝ)) : IsFiniteMeasure (U u L r).variation := by
    let hL := zero_lt_one.trans_le L.property
    letI : Fact (0 < L.val) := ⟨hL⟩
    letI : Nonempty (Fin (r+m)) := ⟨⟨0,by omega⟩⟩
    obtain ⟨N,hN⟩ := ((hBareCut L).eventually_lt_const ENNReal.zero_lt_top).exists
    obtain ⟨_,_,_,_,_,_,Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
    letI : IsFiniteMeasure (Y L N).variation :=
      topCoefficient_finiteVariation (r := r) L hL s hs (Hpot L hL L.property).continuous top 0 N χ β pin
    exact finiteVariation_of_etvDist_lt_top _ (Y L N) (by rwa [VectorMeasure.etvDist_comm])
  have hFinV : IsFiniteMeasure (V u r).variation := by
    obtain ⟨L,hLv⟩ := (hBareVol.eventually_lt_const ENNReal.zero_lt_top).exists
    letI := hFin L
    exact finiteVariation_of_etvDist_lt_top _ (U u L r) (by rwa [VectorMeasure.etvDist_comm])
  let C := ((g : ℂ) / (P.discriminant : ℂ))^r *
    ∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity D g (ω i))⁻¹
  let b (t : ℂ) := (1+t)⁻¹ ^ (f/2) * C * (m.factorial : ℂ) * ∏ i, B i (ω i)
  have hB {α : Type} {l' : Filter α} {F : α → ℂ} {t : ℂ} (ht : 1+t ≠ 0)
      (hF : Tendsto F l' (𝓝 t)) : Tendsto (fun x => b (F x)) l' (𝓝 (b t)) :=
    ((((tendsto_const_nhds.add hF).inv₀ ht).pow _).mul_const C
      |>.mul_const (m.factorial : ℂ)).mul_const (∏ i, B i (ω i))
  let M (N : ℕ) := ((N : ℤ)-k-1).toNat
  have hM : Tendsto M atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop ((n : ℤ)+k+1).toNat] with N hN
    have hN' : (n : ℤ)+k+1 ≤ (N : ℤ) := by omega
    dsimp only [M]
    omega
  refine ⟨fun L => b (Z L) • U u (T L) r,b z • V u r,?_,?_,?_⟩
  · letI := hFinV
    rw [VectorMeasure.variation_smul]
    infer_instance
  · intro L hζ hRatio
    have hU := hFin (T L)
    refine ⟨?_,?_⟩
    · letI := hU
      rw [VectorMeasure.variation_smul]
      infer_instance
    · have h := seed_etvDist_smul_tendsto (hB hζ hRatio) hU ((hBareCut (T L)).comp hM)
      exact h
  · exact seed_etvDist_smul_tendsto (hB hz hZ) hFinV (hBareVol.comp hT)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
