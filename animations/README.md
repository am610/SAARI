# Visualizations of the equal-mass planar proof

The [scientific movie page](https://am610.github.io/saari/animations/saari_equal_mass.html) illustrates the orbital dynamics, the certified eighth-order inertia drift of a nonrigid example, and the three algebraic dimension reductions. The [interactive proof graph](https://am610.github.io/saari/animations/saari_dependency_graph.html) maps the manuscript's dependencies.

For static hosting, keep the HTML pages and the `media/` directory together. The browser selects the supplied WebM or MP4. The page accepts direct chapter links, such as [The tangential divisor](https://am610.github.io/saari/animations/saari_equal_mass.html#d2).

The [plotting source](animate_saari.py) can regenerate the movie from the repository root with NumPy, SciPy, Matplotlib, and FFmpeg with libx264 and libvpx-vp9.

```sh
python -m animations.animate_saari --output-dir /path/to/output
```

The command writes 1920×1080 videos with on-screen captions, a PNG poster, and a JSON record of the numerical accuracy checks. Add `--preview` to render seven representative stills. Use `--ffmpeg /path/to/ffmpeg` to select an encoder from a separate environment.

The rotating configuration is exact. The deforming example integrates the smaller velocity-ratio root in the [reversing-sector certificate](../verification/central_triangle_reversing_certificate.json), scaled to unit initial inertia. Its first seven inertia derivatives vanish, while the eighth is positive. The script checks energy, angular momentum, center-of-mass drift, and numerical agreement under step refinement.

The fixed-potential parallelogram sweep represents a family of shapes. The divisor diagrams label complex distance orders, and the conic is an illustrative real section of the parity argument. The axes use the paper's inward tick convention with reduced type sizes for the 16:9 multi-panel frame.
