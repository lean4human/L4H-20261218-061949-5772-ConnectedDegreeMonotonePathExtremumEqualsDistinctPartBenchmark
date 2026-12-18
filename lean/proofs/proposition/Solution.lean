-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.DegreeMonotone.CaroDegreeMonotoneExtremalRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Combinatorics.Graph.CaroDegreeMonotoneExtremalRefutation.result
  exact Or.inr h
