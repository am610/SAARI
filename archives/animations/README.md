# Rebuild and Edit the Saari Animations

The homepage embeds [the depth GIF](../../animations/media/crossing_orbits_depth.gif). Its [HTML player](../../animations/crossing_orbits_depth.html) and [1080p MOV](../../animations/media/crossing_orbits_depth.mov) use the same simulated orbit. Run the commands below from the repository root.

## Recover the 1080p Version

For a new edit, use your current checkout. To start from the exact version titled **Constant inertia forces rigid rotation**, open its December 5 sources and exports on a separate local branch. [1080p source snapshot](https://github.com/am610/SAARI/tree/de72e0693ccf4753cd643dbc549f15986f91bec6)

```sh
git worktree add -b edit-saari-animation ../SAARI-animation-edit de72e0693ccf4753cd643dbc549f15986f91bec6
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

## Edit the Depth Animation

The title is **Constant inertia forces rigid rotation**. The subtitle occupies two lines.

> In the planar four-body orbit shown here, the formation changes shape.<br>
> Its moment of inertia first departs from its initial value at order t⁸.

| To change | Edit |
| --- | --- |
| Title and cycle length | In the depth branch of `render_variant()`, set `title` and `model["duration"]`. The title supplies the browser tab, page heading, and text drawn in every frame. [Crossing renderer](../../animations/render_crossing_orbits.py) |
| Subtitle, colors, camera, or credits | In `drawBase()`, the two depth-only `label()` calls place the subtitle below the title. Use the superscript `⁸` for the power in canvas text. The same file holds the palette (`C` and `colors`), depth projection (`spaceTime()`), animation credit, and Spitzer photo credit. Each render overwrites the generated depth HTML. [Editable player template](../../animations/crossing_orbits.html) |
| Slowdown, pause, and restart | `rampSeconds` gives each depth arrival a one-second slowdown and a one-second restart. `arrivalHold` sets the one-second pause. `modelTime()` maps playback seconds to the simulated orbit. [Editable player template](../../animations/crossing_orbits.html) |
| Homepage figure caption and alt text | Edit `<figure id="animations">`. It displays the GIF on screen and the JPEG in print. [Homepage](../../index.html) |

## Render and Check the Depth Exports

With the environment active, run both commands after a title, subtitle, or timing change. The first rebuilds the player, MOV, and GIF. The second refreshes the print still at 14.5 seconds, after both stars have passed the marker.

```sh
python -m animations.render_crossing_orbits --view depth
ffmpeg -v error -y -ss 14.5 -i animations/media/crossing_orbits_depth.gif \
  -frames:v 1 -q:v 2 -update 1 animations/media/crossing_orbits_depth_still.jpg
```

For a single export, append `--mov-only` or `--gif-only` to the Python command. Both options refresh the depth HTML. Use `--view planar` for the flat companion or `--view both` after an edit shared by both players. The [shared exporter](../../animations/render_plate1.py) sets the MOV recording rate and replay count.

| Output in `animations/media/` | Expected result |
| --- | --- |
| `crossing_orbits_depth.mov` | H.264, 1920 × 1080 at 25 fps. Three 18-second cycles, 54 seconds and 1,350 frames in total. |
| `crossing_orbits_depth.gif` | 1056 × 578, 300 frames per 18-second cycle, looping indefinitely. |
| `crossing_orbits_depth_still.jpg` | 1056 × 578. Both stars have passed the marked point. |

```sh
for file in animations/media/crossing_orbits_depth.mov animations/media/crossing_orbits_depth.gif; do
  ffprobe -v error -select_streams v:0 \
    -show_entries stream=codec_name,width,height,avg_frame_rate,nb_frames:format=duration \
    -of compact "$file"
done
```

Open the [depth player](../../animations/crossing_orbits_depth.html) and use the two visit buttons. Star 4 reaches the marker at model time 0.41926 and Star 1 at 0.52880. In either export, check the first pause at 8.1 **playback seconds** and the second at 11.7. Height in the left panel represents elapsed model time. Check that the title clears the model-time readout and the subtitle’s final `t⁸` is visible at GIF size.

For byte-identical copies, use the files in `animations/media/` from the 1080p snapshot. A clean rebuild reproduced the HTML and JPEG exactly. Three of the 300 GIF frames and four frames per MOV cycle had pixel differences near the start. The crossing pauses matched in both formats.

### Recover the Earlier 12-Second Cycle

The December 3 version used a 12-second GIF cycle and a 1440 × 788 MOV with three replays. To reproduce it, check out `2410794c1c0fda83aeeaaef9e3224e2af8aff442` in a separate worktree, run `python -m animations.render_crossing_orbits --view depth`, and extract the still at 9.5 seconds. Its GIF SHA-256 is `4aec3da6d1636c5451bb285a5559091da06ffe1f12ee820bcb5ef3b2edcc62e5`. The original archive check used macOS, Python 3.12.13, Chrome 158.0.8127.108, and FFmpeg 9.1. [December 3 snapshot](https://github.com/am610/SAARI/tree/2410794c1c0fda83aeeaaef9e3224e2af8aff442)

## Rebuild the Other Animations

Run these commands from the repository root with the virtual environment active. The short renderers write their finished exports into `animations/media/`.

For the **authors and orbit collage**, run `python -m animations.render_authors_grid --gif-only`. The bottom-right panel uses the [wider studio portrait of Phuong Cao](../../press-kit/photos/phuong_cao_wide.jpg) from the [PQSee team page](https://pqsee.com/expertise/), scaled to match Ayan Mitra’s face size. The renderer combines both portraits with the depth player’s transparent orbit layer and the supplied `nancy-grace-roman-space-telescope-carina-nebula-complex.png` at the repository root. It rotates the Carina image 90° counterclockwise before center-cropping it to the left panel. It writes the 1080 × 630 loop to [authors_and_orbit_grid.gif](../../assets/story_figures/authors_and_orbit_grid.gif). [Roman image credits](https://science.nasa.gov/asset/roman/carina-nebula-complex/)

| Animation | What to edit | Render command and outputs |
| --- | --- | --- |
| Rotating Plate 1 | [Plate geometry and camera defaults](../../assets/generate_plate1_what_is_saari.py) in `Plate1Config` and `plate1_geometry()`. Edit [the player](../../animations/plate1_quartets.html) for panel labels and drawing. | `python -m animations.render_plate1` regenerates the HTML data and three GIF/MOV pairs named `plate1_quartets`, `plate1_rigid_pinwheel`, and `plate1_shape_shifting_quartet`. |
| The shape of gravity | Edit `LEVELS` and `streamlines()` in the [field generator](../../animations/render_gravity_volume.py), or `camera` and the shaders in the [WebGL player](../../animations/gravity_volume.html). | `python -m animations.render_gravity_volume` writes the HTML data, MP4, GIF, repeated MOV, and JPEG poster. Use `--data-only` to refresh just the player. The script downloads and checks the original Spitzer JPEG. For an offline render, pass `--background /path/to/original.jpg` with that exact image. |
| Animated potential sheets | Edit [render_potential_textbook.py](../../animations/render_potential_textbook.py). Both panels use the same camera. `PIXELS` sets the magnification in pixels per model unit, `VIEW_RADIUS` sets the outer edge of the mesh, and `ANGLE` and `ELEV` set the viewing direction. `static_page()` sets the text boxes and `frame()` draws the callouts. `H = 0.22` is the sampling height above the orbital plane. Update the footer if you change it. | `python -m animations.render_potential_textbook --preview /tmp/sheets.png --time 0.62` makes one still at model time 0.62. Run `python -m animations.render_potential_textbook --gif-only` to rebuild the GIF. Omit `--gif-only` to also export the MP4, repeated MOV, and JPEG poster. |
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
