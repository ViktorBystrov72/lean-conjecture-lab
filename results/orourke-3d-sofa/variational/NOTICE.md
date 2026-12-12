# Double-screw trajectory data

[double-screw-rational-knots.txt](double-screw-rational-knots.txt) is an adaptation of
[double_screw.json](https://github.com/shane-fan/sofa3d-snake-corridor/blob/ea2a23b2b136fb3e616d8fdb9507e42f916f76b8/paths/double_screw.json),
© 2026 Shane Fan. The original pose data and this adapted data file are available
under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
See the [original data license](https://github.com/shane-fan/sofa3d-snake-corridor/blob/ea2a23b2b136fb3e616d8fdb9507e42f916f76b8/LICENSE-DATA).

The [generator](double_screw_knots.py) subdivides the original steps, converts
the rotations to quaternions, rounds the samples to multiples of $2^{-40}$,
fixes the end poses and aligns signs of consecutive quaternions. The
[certificate](DOUBLE_SCREW.md#the-exact-path) uses these integers and a
rational interpolation between successive knots.

| File | SHA-256 |
| --- | --- |
| Original JSON | `afc9645fdbe284b95f03cfe43fd86c0693dd83cea9ffcc33c94941380604075e` |
| Adapted knots | `bfb925a18056a587ef8509cd7dca0c030b4c6853265a8f211d5e5626ecf81dcf` |
