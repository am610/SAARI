# Visualizations of the equal-mass planar proof

## Animation gallery

The previews loop here on GitHub. Open a player to use its interactive controls.

### Crossing orbits

[![Two stars pass through the same point at different times.](media/crossing_orbits.gif)](https://am610.github.io/SAARI/animations/crossing_orbits.html)

[Open interactive player](https://am610.github.io/SAARI/animations/crossing_orbits.html)

### Crossing orbits with time shown as height

[![The vertical axis separates the two visits to the crossing.](media/crossing_orbits_depth.gif)](https://am610.github.io/SAARI/animations/crossing_orbits_depth.html)

[Open interactive player](https://am610.github.io/SAARI/animations/crossing_orbits_depth.html)

### The shape of gravity

[![A three dimensional view of the gravitational field around four equal masses.](media/gravity_volume.gif)](https://am610.github.io/SAARI/animations/gravity_volume.html)

[Open interactive player](https://am610.github.io/SAARI/animations/gravity_volume.html)

### Rigid and deforming quartets

[![Compare a rigid rotation with a motion that changes shape.](media/plate1_quartets.gif)](https://am610.github.io/SAARI/animations/plate1_quartets.html)

[Open interactive player](https://am610.github.io/SAARI/animations/plate1_quartets.html)

### Animated potential sheets

[![Compare the gravitational potential above the two configurations.](media/potential_textbook.gif)](https://am610.github.io/SAARI/animations/potential_textbook.html)

[Open interactive player](https://am610.github.io/SAARI/animations/potential_textbook.html)

### The proof in motion

[![Preview of the scientific film](media/saari_equal_mass_poster.png)](https://saariproject.web.illinois.edu/animations/saari_equal_mass.html)

[Watch the full film](https://saariproject.web.illinois.edu/animations/saari_equal_mass.html)

## How to reproduce the animations

To recover a published version, edit an animation, and rebuild its exports, see the [animation archive guide](../archives/animations/README.md).

The [scientific movie page](https://saariproject.web.illinois.edu/animations/saari_equal_mass.html) illustrates the orbital dynamics, the certified eighth-order inertia drift of a nonrigid example, and the three algebraic dimension reductions. The [interactive proof graph](https://saariproject.web.illinois.edu/animations/saari_dependency_graph.html) maps the manuscript's dependencies.

For static hosting, keep the HTML pages and the `media/` directory together. The browser selects the supplied WebM or MP4. The page accepts direct chapter links, such as [The tangential divisor](https://saariproject.web.illinois.edu/animations/saari_equal_mass.html#d2).

The [plotting source](animate_saari.py) can regenerate the movie from the repository root with NumPy, SciPy, Matplotlib, and FFmpeg with libx264 and libvpx-vp9.

```sh
python -m animations.animate_saari --output-dir /path/to/output
```

The seven-chapter film uses TeX Gyre Heros (regular, bold, and italic) and the Illinois blue and orange palette. Install the font family before rendering. The command writes 1920×1080 videos with on-screen captions, a PNG poster, and a JSON record of the numerical accuracy checks. Add `--preview` to render seven representative stills. Use `--ffmpeg /path/to/ffmpeg` to select an encoder from a separate environment.

The rotating configuration is exact. The deforming example integrates the smaller velocity-ratio root in the [reversing-sector certificate](../verification/central_triangle_reversing_certificate.json), scaled to unit initial inertia. Its first seven inertia derivatives vanish, while the eighth is positive. The script checks energy, angular momentum, center-of-mass drift, and numerical agreement under step refinement.

The fixed-potential parallelogram sweep represents a family of shapes. The divisor diagrams label complex distance orders, and the conic is an illustrative real section of the parity argument. The axes use the paper's inward tick convention with reduced type sizes for the 16:9 multi-panel frame.

## Crossing orbits

[Crossing orbits](crossing_orbits.html) follows the smaller-root equal-mass launch from the reversing-sector certificate. Its two cameras stay fixed. The left panel shows the whole orbit, and the overhead detail follows the tracks of stars 4 and 1 near a selected crossing. The two visit buttons pause at the corresponding model times. The intersection and arrival times are numerical results for this launch. The manuscript’s theorem concerns collision-free orbits with constant inertia.

To rebuild **Constant inertia forces rigid rotation** from the repository root, run `python -m animations.render_crossing_orbits --view depth`. This writes the [depth player](crossing_orbits_depth.html), the [18-second looping GIF](media/crossing_orbits_depth.gif), and the [54-second 1080p MOV](media/crossing_orbits_depth.mov). The archive guide covers title and subtitle edits, the one-second crossing pauses, the separate print still, and playback checks. [Editing instructions](../archives/animations/README.md#edit-the-depth-animation) · [Export commands](../archives/animations/README.md#render-and-check-the-depth-exports)

Use `--view planar` for the [planar GIF](media/crossing_orbits.gif) and [MOV](media/crossing_orbits.mov), or `--view both` to rebuild both players. The renderer takes the Spitzer backdrop from `gravity_volume.html` and embeds it in each player.

## The shape of gravity

[The 3D field player](gravity_volume.html) shows the triangle-and-center relative equilibrium. Switch among oblique, overhead and edge-on views, isolate either potential level, or follow the acceleration field lines. Each 12-second cycle spans one full orbit. The [1080p film](media/gravity_volume.mp4) also plays on devices without WebGL 2.

Run `python -m animations.render_gravity_volume` to compute the potential meshes, integrate the field lines, embed the data in the player and render the exports. This adds scikit-image and Pillow to the Plate 1 renderer’s dependencies. The generator retrieves the credited [Spitzer Galactic Center image](https://science.nasa.gov/asset/webb/the-galactic-center-in-infrared-light-spitzer/) and checks its SHA-256 digest. To use a local copy, pass `--background /path/to/original.jpg`.


## Animated potential sheets

[The impossible dance](potential_textbook.html) follows the layout of the potential-well reference plate. Two animated diagrams compare the rigid and deforming equal-mass solutions. Each blue sheet plots the Newtonian test potential 0.22 length units above the plane. The animation pauses at the reference time, 0.62.

Run `python -m animations.render_potential_textbook` for its 1080p film, looping GIF, three-replay MOV, and poster. The frame renderer uses the regular and bold TeX Gyre Heros fonts.
