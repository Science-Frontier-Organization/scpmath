import FirstBatch.IV.Process
import FirstBatch.IV.GridPath

/-! # Projection to half-open squares away from the diagonal -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

def pixel (M : ℕ) (p : Plane) : Edge := (⌊(M:ℝ)*p.1⌋₊,⌊(M:ℝ)*p.2⌋₊)

def raster (M N : ℕ) (S : Cloud) : Config := (S.filter (fun p => p ∈ triangle N)).image (pixel M) ∩ window 0 (N*M)

end
end FirstBatch.IV.Poisson
