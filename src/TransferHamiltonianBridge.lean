/-
Copyright (c) 2026 Eduardo Nava Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava Hernandez
-/
import Z2Final
import TransferBridge

/-!
# Transfer Hamiltonian Spectral Gap from the `Z₂` Wilson Area Law

Connects `Z2Final.z2_gap_twelve` and `TransferBridge.transfer_spectral_gap_wilson`
to the transfer-matrix Hamiltonian `H = -(1 / aLat) * log T` on a lattice of
spacing `aLat > 0`.

## Main results

- `transferEnergy`: `E(aLat, μ) = -(1 / aLat) * log μ`.
- `transferEnergy_sub_eq`: `E(aLat, μ_j) - E(aLat, μ₀) = (1 / aLat) * log (μ₀ / μ_j)`.
- `transferHamiltonian_gap_of_wilson`: lifts `TransferBridge.transfer_spectral_gap_wilson`
  directly to `E_j - E₀ ≥ (R * log (t' / t) - 8 * log (1 + a)) / aLat`.
- `z2_transferHamiltonian_gap`: lifts `Z2Final.z2_gap_twelve` (pure `Z₂` Wilson gauge
  theory with polymer / Kotecký–Preiss area law and degree bound `12`) directly to a
  strictly positive Hamiltonian energy gap `E_j - E₀ ≥ (R / aLat) * log (t' / tanh β) > 0`.
-/

namespace TransferHamiltonianBridge

open Real Matrix Finset SpectralGap SurgeryGapClosure Z2Final

/-- Energy associated with a positive eigenvalue `μ` of the transfer matrix `T`
under `H = -(1 / aLat) * log T` with lattice spacing `aLat`. -/
noncomputable def transferEnergy (aLat μ : ℝ) : ℝ :=
  -(1 / aLat) * Real.log μ

/-- Energy difference of the transfer Hamiltonian:
`E_j - E₀ = (1 / aLat) * log (μ₀ / μ_j)`. -/
theorem transferEnergy_sub_eq {aLat μ₀ μj : ℝ} (hμ₀ : 0 < μ₀) (hμj : 0 < μj) :
    transferEnergy aLat μj - transferEnergy aLat μ₀ = (1 / aLat) * Real.log (μ₀ / μj) := by
  unfold transferEnergy
  rw [Real.log_div hμ₀.ne' hμj.ne']
  ring

/-- General transfer-Hamiltonian gap bound from `TransferBridge.transfer_spectral_gap_wilson`. -/
theorem transferHamiltonian_gap_of_wilson {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsHermitian) (hPSD : ∀ i : Fin n, 0 ≤ hT.eigenvalues i)
    {aLat μ0 t t' a C : ℝ} (haLat : 0 < aLat) (hμ0 : 0 < μ0)
    (ht : 0 < t) (htt' : t < t') (ha : 0 ≤ a) (hC : 0 ≤ C) (R : ℕ)
    (x : Fin n → ℝ) (j : Fin n) (hj : coeff hT j x ≠ 0) (hμj_pos : 0 < hT.eigenvalues j)
    (h_decay : ∀ k : ℕ, x ⬝ᵥ ((T ^ k) *ᵥ x) ≤
      C * ((t / t') ^ R * (1 + a) ^ 8) ^ k * (μ0 ^ k * (x ⬝ᵥ x))) :
    ((R : ℝ) * Real.log (t' / t) - 8 * Real.log (1 + a)) / aLat ≤
      transferEnergy aLat (hT.eigenvalues j) - transferEnergy aLat μ0 := by
  rw [transferEnergy_sub_eq hμ0 hμj_pos]
  have h_gap := TransferBridge.transfer_spectral_gap_wilson hT hPSD hμ0 ht htt' ha hC R
    x j hj hμj_pos h_decay
  have h_mul := mul_le_mul_of_nonneg_right h_gap (div_nonneg zero_le_one haLat.le)
  have heq1 : ((R : ℝ) * Real.log (t' / t) - 8 * Real.log (1 + a)) * (1 / aLat) =
      ((R : ℝ) * Real.log (t' / t) - 8 * Real.log (1 + a)) / aLat := by ring
  have heq2 : Real.log (μ0 / hT.eigenvalues j) * (1 / aLat) =
      (1 / aLat) * Real.log (μ0 / hT.eigenvalues j) := by ring
  rwa [heq1, heq2] at h_mul

/-- Effective string tension in `H = -(1 / aLat) * log T` induced by the `Z₂` strong-coupling
area law: `σ = (1 / aLat) * log (t' / tanh β)`. -/
noncomputable def z2EffectiveStringTension (aLat β t' : ℝ) : ℝ :=
  (1 / aLat) * Real.log (t' / Real.tanh β)

theorem z2EffectiveStringTension_pos {aLat β t' : ℝ} (haLat : 0 < aLat) (hβ : 0 < β)
    (htt' : Real.tanh β < t') : 0 < z2EffectiveStringTension aLat β t' := by
  have htanh : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsinh : 0 < Real.sinh β := by
      rw [Real.sinh_eq]
      have hexp : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
      linarith
    exact div_pos hsinh (Real.cosh_pos β)
  have h_one_lt : 1 < t' / Real.tanh β := (one_lt_div htanh).mpr htt'
  exact mul_pos (div_pos zero_lt_one haLat) (Real.log_pos h_one_lt)

open Classical in
/-- **Transfer Hamiltonian Mass Gap for `Z₂` Wilson Lattice Gauge Theory**:
Directly from `Z2Final.z2_gap_twelve` (without extra axioms or `sorry`), the excited-state
energy `E_j = -(1 / aLat) log μ_j` exceeds the ground-state energy `E₀ = -(1 / aLat) log λ₀`
by at least `(R / aLat) * log (t' / tanh β) > 0`. -/
theorem z2_transferHamiltonian_gap (A C : ℕ) (β aLat : ℝ) (hβ : 0 < β) (haLat : 0 < aLat)
    {t' a : ℝ} (htt' : Real.tanh β < t') (ha : 0 ≤ a)
    (hta : t' * (1 + a) ^ 12 ≤ a) (R : ℕ) (hR : R ≤ A) (hR_pos : 0 < R) (k₀ : Fin (C + 1))
    (j : Fin (Fintype.card (Z2WilsonGap.Idx A C)))
    (hj : coeff (hPSDf A C β hβ.le).1 j (xvec A C β hβ.le R k₀) ≠ 0)
    (hμj : 0 < (hPSDf A C β hβ.le).1.eigenvalues j) :
    z2EffectiveStringTension aLat β t' * (R : ℝ) ≤
        transferEnergy aLat ((hPSDf A C β hβ.le).1.eigenvalues j) -
          transferEnergy aLat (lam0 A C β hβ.le) ∧
      0 < transferEnergy aLat ((hPSDf A C β hβ.le).1.eigenvalues j) -
          transferEnergy aLat (lam0 A C β hβ.le) := by
  have hμ0 : 0 < lam0 A C β hβ.le := lam0_pos A C β hβ.le
  have h_z2 := z2_gap_twelve A C β hβ htt' ha hta R hR k₀ j hj hμj
  rw [transferEnergy_sub_eq hμ0 hμj]
  have h_mul := mul_le_mul_of_nonneg_left h_z2 (div_nonneg zero_le_one haLat.le)
  have heq : (1 / aLat) * ((R : ℝ) * Real.log (t' / Real.tanh β)) =
      z2EffectiveStringTension aLat β t' * (R : ℝ) := by
    unfold z2EffectiveStringTension
    ring
  rw [heq] at h_mul
  have hσ := z2EffectiveStringTension_pos haLat hβ htt'
  have h_pos : 0 < z2EffectiveStringTension aLat β t' * (R : ℝ) :=
    mul_pos hσ (Nat.cast_pos.mpr hR_pos)
  exact ⟨h_mul, lt_of_lt_of_le h_pos h_mul⟩

#print axioms z2_transferHamiltonian_gap

end TransferHamiltonianBridge
