namespace Utils

def str_to_arr (s : String) : Array Char :=
  String.foldl (λ acc c => Array.push acc c) (Array.emptyWithCapacity (String.length s)) s

end Utils
