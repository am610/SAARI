# Rebuild and Edit the Saari Animations

The homepage features `crossing_orbits_depth.gif`. To change its labels, colors, or camera, edit [crossing_orbits.html](../../animations/crossing_orbits.html). The renderer uses that file for both views and regenerates `crossing_orbits_depth.html` on every depth render.

## Recover the Published Version

From a clone of the SAARI repository, these commands open the published December 3, 2026 sources and exports on a new local branch. You can edit this copy independently of your current checkout. To work on the latest sources instead, skip this step and run the remaining commands from your repository root. [Published source snapshot](https://github.com/am610/SAARI/tree/2410794c1c0fda83aeeaaef9e3224e2af8aff442)

```sh
git worktree add -b edit-saari-animation ../SAARI-animation-edit 2410794c1c0fda83aeeaaef9e3224e2af8aff442
cd ../SAARI-animation-edit
```

## Set Up the Render Environment

Use Python 3.12 and install FFmpeg with the `libx264` and `libvpx-vp9` encoders. On macOS with Homebrew, `brew install python@3.12 ffmpeg` supplies the command-line tools. These are the Python package versions used to check the recipes.

```sh
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install numpy==2.5.5 scipy==1.18.1 matplotlib==3.11.2 pillow==13.0.0 playwright==1.65.3 scikit-image==0.26.0
python -m playwright install chromium
```

The browser renderer also supports an installed Google Chrome when Playwright’s Chromium is absent. The gravity-volume renderer needs WebGL 2. For the Illinois film and textbook sheets, install the TeX Gyre Heros OpenType family. On macOS place the regular, bold, italic and bold-italic OTF files in `~/Library/Fonts/`. The sheet renderer also looks up the regular and bold files with `kpsewhich`.

## Edit the Homepage Animation

1. Set the depth title in `render_variant()` in the [crossing renderer](../../animations/render_crossing_orbits.py). In [crossing_orbits.html](../../animations/crossing_orbits.html), edit `drawBase()` for the subtitle and animation credit, `C` and `colors` for the palette, or `spaceTime()` for the depth projection. The homepage caption is in [index.html](../../index.html). In the current depth player, `rampSeconds` sets the slowdown and restart time, and `arrivalHold` sets the pause at each visit. The photography credit below the canvas identifies the Spitzer backdrop.
2. For the current 1080p MOV, run `python -m animations.render_crossing_orbits --view depth --mov-only`. It renders three 18-second cycles at 25 fps. Each arrival has a one-second slowdown, a one-second pause, and a one-second restart. To update the homepage GIF as well, run the commands below. At 14.5 seconds both visits have occurred. Use 9.5 seconds in the original 12-second snapshot.

   ```sh
   python -m animations.render_crossing_orbits --view depth
   ffmpeg -v error -y -ss 14.5 -i animations/media/crossing_orbits_depth.gif \
     -frames:v 1 -q:v 2 -update 1 animations/media/crossing_orbits_depth_still.jpg
   ```

3. Open `animations/crossing_orbits_depth.html` in a browser and use the two visit buttons. Star 4 reaches the marked position at model time 0.41926. Star 1 arrives at 0.52880. Both bodies move in the same plane. Height on the left records time. These values apply to the published launch. The [renderer](../../animations/render_crossing_orbits.py) recomputes both visits, checks their intersection, and reads the star background from the committed `gravity_volume.html`.
4. Open `index.html#animations` to inspect the embedded GIF. The current MOV is 1920 × 1080 and lasts 54 seconds. The original snapshot MOV was 1440 × 788 and ran for 36 seconds. The homepage GIF is a separate 1056 × 578 export. Inspect either export with FFprobe.

   ```sh
   ffprobe -v error -select_streams v:0 -show_entries stream=width,height:format=duration \
     -of default=noprint_wrappers=1 animations/media/crossing_orbits_depth.mov
   ```

For an exact reproduction, the published GIF’s SHA-256 is `4aec3da6d1636c5451bb285a5559091da06ffe1f12ee820bcb5ef3b2edcc62e5`. The archive check reproduced the GIF, MOV, and still byte for byte on macOS with Python 3.12.13, Chrome 158.0.8127.108, and FFmpeg 9.1.

Use `--view depth --gif-only` for a GIF-only revision, `--view planar` for the flat companion, or `--view both` to export both views after a shared edit. All three modes refresh the selected HTML players. The [shared exporter](../../animations/render_plate1.py) sets the recording rate (`FPS = 25`), default cycle length (`DURATION = 12` seconds), and MOV repeats (`REPLAYS = 3`). The [crossing renderer](../../animations/render_crossing_orbits.py) sets the depth cycle to 18 seconds.

## Rebuild the Other Animations

Run these commands from the repository root with the virtual environment active. The short renderers write their finished exports into `animations/media/`.

| Animation | What to edit | Render command and outputs |
| --- | --- | --- |
| Rotating Plate 1 | [Plate geometry and camera defaults](../../assets/generate_plate1_what_is_saari.py) in `Plate1Config` and `plate1_geometry()`. Edit [the player](../../animations/plate1_quartets.html) for panel labels and drawing. | `python -m animations.render_plate1` regenerates the HTML data and three GIF/MOV pairs named `plate1_quartets`, `plate1_rigid_pinwheel`, and `plate1_shape_shifting_quartet`. |
| The shape of gravity | Edit `LEVELS` and `streamlines()` in the [field generator](../../animations/render_gravity_volume.py), or `camera` and the shaders in the [WebGL player](../../animations/gravity_volume.html). | `python -m animations.render_gravity_volume` writes the HTML data, MP4, GIF, repeated MOV, and JPEG poster. Use `--data-only` to refresh just the player. The script downloads and checks the original Spitzer JPEG. For an offline render, pass `--background /path/to/original.jpg` with that exact image. |
| Animated potential sheets | Edit [render_potential_textbook.py](../../animations/render_potential_textbook.py). `static_page()` sets the text boxes, `frame()` draws the callouts, and `ANGLE` and `ELEV` set the view. `H = 0.22` is the sampling height above the orbital plane. Update the footer if you change it. | `python -m animations.render_potential_textbook --preview /tmp/sheets.png --time 0.62` makes one still at model time 0.62. Run `python -m animations.render_potential_textbook` for the MP4, GIF, repeated MOV, and JPEG poster. |
| Illinois equal-mass film | Edit the palette, `FIG_STYLE`, chapter drawing functions, and `scenes()` timeline in [animate_saari.py](../../animations/animate_saari.py). If chapter lengths change, update the timestamps in [the player](../../animations/saari_equal_mass.html). | `python -m animations.animate_saari --output-dir /tmp/saari-film-preview --preview` renders seven chapter stills. Use the commands below for the 92-second MP4, WebM, PNG poster, and numerical checks. |
| Press-kit proof film | Edit the palette, `scene_*` functions, and `build_scenes()` in [animate_saari_scifi.py](../../press-kit/animate_saari_scifi.py). | `python press-kit/animate_saari_scifi.py --output-dir press-kit/animations` renders the separate 74-second MP4, WebM, and PNG poster. |

To rebuild the Illinois film, render into a working directory and copy the four outputs to the filenames used by its player. The renderer calls its check file `numerical_diagnostics.json`. The player links to `saari_equal_mass_diagnostics.json`.

```sh
film_dir=$(mktemp -d)
python -m animations.animate_saari --output-dir "$film_dir"
cp "$film_dir"/saari_equal_mass.mp4 "$film_dir"/saari_equal_mass.webm \
  "$film_dir"/saari_equal_mass_poster.png animations/media/
cp "$film_dir"/numerical_diagnostics.json animations/media/saari_equal_mass_diagnostics.json
```

The press portal serves its own copies. To release the same Illinois film there, copy `animations/media/saari_equal_mass*` to `press-kit/animations/` after reviewing the render.

## Changing the Orbit

The crossing, Plate 1, textbook sheets, and Illinois film share `integrate_control()` in [animate_saari.py](../../animations/animate_saari.py). It reads the smaller-root launch from the [reversing-sector certificate](../../verification/central_triangle_reversing_certificate.json) and checks conservation and integration accuracy. If you change the launch, rerun the numerical checks and revisit the eighth-order captions and crossing labels. The gravity volume uses its own rigid configuration in `STARS` and checks its force balance separately.
