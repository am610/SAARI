"""Animate the two-column potential-sheet plate with TeX Gyre Heros.

Run python -m animations.render_potential_textbook. For a still, pass
--preview /tmp/sheet.png --time 0.62. Requires Pillow and the animate_saari
numerical dependencies, FFmpeg, and the regular and bold TeX Gyre Heros OTFs.
"""

import argparse
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from PIL import Image, ImageDraw, ImageFont

from animations.animate_saari import integrate_control, rotate, TIME_MAX
from animations.render_plate1 import MEDIA, DURATION, FPS, export_gif, export_loop

NAME = "potential_textbook"
SIZE = (1920, 1080)
BG = "#03050B"
INK = "#F2F5F9"
TEXT = "#C3CFDD"
DIM = "#92A5BB"
CYAN = "#78D4FC"
GOLD = "#FACC15"
AMBER = "#FF963C"
PINK = "#F472B6"
H = 0.22
ANGLE = np.radians(-54)
ELEV = np.radians(47)
PAIRS = list(combinations(range(4), 2))
VIEW_RADIUS = 1.10
LIGHT_FALLOFF_RADIUS = 1.76
POLAR_R = np.linspace(0, VIEW_RADIUS, 49)
POLAR_A = np.linspace(0, 2*np.pi, 109)
R, A = np.meshgrid(POLAR_R, POLAR_A)
X, Y = R*np.cos(A), R*np.sin(A)
CAMERA_Y = 462
PIXELS = 350


@lru_cache
def font(size, bold=False):
    name = "texgyreheros-" + ("bold" if bold else "regular") + ".otf"
    path = Path.home() / "Library" / "Fonts" / name
    if not path.is_file() and shutil.which("kpsewhich"):
        path = Path(subprocess.check_output(["kpsewhich", name], text=True).strip())
    if not path.is_file():
        raise FileNotFoundError(f"Install TeX Gyre Heros ({name}) before rendering.")
    return ImageFont.truetype(str(path), size)


def text(d, xy, string, size=23, color=TEXT, bold=False, anchor="ls"):
    d.text(xy, string, font=font(size, bold), fill=color, anchor=anchor)


def project(x, y, z, cx):
    side = -x*np.sin(ANGLE) + y*np.cos(ANGLE)
    axial = x*np.cos(ANGLE) + y*np.sin(ANGLE)
    return np.stack((cx+PIXELS*side, CAMERA_Y+PIXELS*(axial*np.sin(ELEV)-z*np.cos(ELEV))), axis=-1)


def sheet(x, y, q):
    # The exact test potential at z=H is finite everywhere. The bodies
    # themselves evolve in z=0 under the unsoftened Newtonian equations.
    potential = sum(-1/np.sqrt((x-p[0])**2+(y-p[1])**2+H**2) for p in q)
    return .131*(potential+2.25)


def glossy_sphere(d, x, y, radius=19):
    for r in range(radius, 0, -1):
        s = 1-r/radius
        cx = x-2.8*s
        cy = y-3.6*s
        color = tuple(round(v) for v in (10+60*s, 31+107*s, 64+139*s))
        d.ellipse((cx-r,cy-r,cx+r,cy+r),fill=color)
    d.arc((x-radius,y-radius,x+radius,y+radius),22,158,fill="#84CAED",width=2)


def draw_bowl(d, cx, q, history, rigid):
    z = sheet(X,Y,q)
    xy = project(X,Y,z,cx)
    # Paint distant surface patches first for the fixed oblique view.
    axial = X*np.cos(ANGLE)+Y*np.sin(ANGLE)
    depth = axial*np.cos(ELEV)+z*np.sin(ELEV)
    def cells(a):
        return np.stack((a[:-1,:-1],a[1:,:-1],a[1:,1:],a[:-1,1:]),axis=2)
    coords = np.rint(cells(xy)).astype(int).reshape(-1,4,2)
    sort = np.argsort(cells(depth).mean(axis=2),axis=None)
    # Analytic surface normals provide directional lighting for the blue sheet.
    nx,ny = np.zeros_like(X),np.zeros_like(Y)
    for bx,by in q:
        dx,dy = X-bx,Y-by
        inv = .131/(dx*dx+dy*dy+H*H)**1.5
        nx-=dx*inv
        ny-=dy*inv
    light = np.clip((-.42*nx+.32*ny+.85)/np.sqrt(nx*nx+ny*ny+1),.05,1)
    value = np.clip((.15+.85*light)*(.26+.74*(1-(R/LIGHT_FALLOFF_RADIUS)**1.35)),0,1)
    v=cells(value).mean(axis=2).ravel()
    stops=np.array([0,.25,.55,.78,1])
    ramp=np.array([[3,13,29],[6,35,63],[9,78,119],[20,135,180],[121,215,238]])
    rgb=np.round(np.stack([np.interp(v,stops,ramp[:,k]) for k in range(3)],axis=1)).astype(int)
    for idx in sort:
        pts=[tuple(p) for p in coords[idx].tolist()]
        d.polygon(pts,fill=tuple(rgb[idx].tolist()))
    for ray in xy[::9]:
        d.line([tuple(p) for p in ray],fill="#47718B",width=1)
    for ring in xy[:,6::6].transpose(1,0,2):
        d.line([tuple(p) for p in ring],fill="#547C96",width=2)
    # Lift the diagram markers slightly above the sheet to keep them legible.
    def on_surface(pos):
        x,y=pos.T
        return project(x,y,sheet(x,y,q)+.065,cx)
    nodes=on_surface(q)
    for i,j in PAIRS:
        a,b=nodes[[i,j]]
        if rigid:
            d.line((tuple(a),tuple(b)),fill="#5BB6DD",width=2)
        else:
            n=max(1,round(np.linalg.norm(b-a)/10))
            for k in range(n):
                d.line((tuple(a+(b-a)*k/n),tuple(a+(b-a)*(k+.57)/n)),fill=PINK,width=2)
    for b in range(4):
        pts=on_surface(history[:,b,:]).tolist()
        col=GOLD if rigid else ("#FF7EA1" if b==3 else AMBER)
        d.line([tuple(p) for p in pts],fill=col,width=4,joint="curve")
    for b in np.argsort(q[:,0]*np.cos(ANGLE)+q[:,1]*np.sin(ANGLE)):
        glossy_sphere(d,*nodes[b])
    return nodes


def static_page():
    im=Image.new("RGB",SIZE,BG)
    d=ImageDraw.Draw(im)
    text(d,(78,83),"THE IMPOSSIBLE DANCE  ·  NEWTONIAN GRAVITY FORBIDS CONSTANT-INERTIA SHAPE SHIFTING",35,INK,True)
    intro=[
        (80,["Four equal masses attract each other under Newtonian gravity.",
             "Can their formation change shape while its moment of inertia",
             "about the center of mass stays constant?"]),
        (997,["Both motions begin with the same equilateral triangle and a fourth",
              "mass at its center. Only the launch velocities differ. The two blue",
              "sheets show how each system’s gravitational potential evolves."]),
    ]
    for x,lines in intro:
        for i,s in enumerate(lines):text(d,(x,139+i*30),s,23)
    for x,n,title,lines in [
        (78,"1","UNIFORM RIGID ROTATION",["The triangle rotates with all six pairwise distances fixed. The potential",
             "pattern turns with it and stays stationary in a co-rotating frame."]),
        (990,"2","DEFORMING FOUR-BODY MOTION",["At launch the first seven inertia derivatives vanish. The eighth is positive,",
             "so the moment of inertia first departs from its launch value at order eight."])]:
        d.rectangle((x,820,x+851,979),fill="#080F1A")
        d.line((x,820,x+851,820),fill="#2A4761",width=2)
        text(d,(x+18,860),n+"   "+title,25,INK,True)
        for i,s in enumerate(lines):text(d,(x+18,899+i*28),s,21)
    text(d,(78,1031),"Sheet height shows the test potential 0.22 length units above the orbital plane. Gold and orange lines trace recent motion.",21,DIM)
    return im


def callout(d, x,y,title,sub,tip,accent=False):
    text(d,(x,y-27),sub,19,DIM,anchor="ms")
    text(d,(x,y),title,22,CYAN if accent else INK,True,"ms")
    # Leave room beneath the label before the leader starts.
    dx,dy=map(float,tip)
    d.line([(x,y+12),(x,y+39),(dx,dy)],fill="#BAD2E3",width=2)
    d.ellipse((dx-3,dy-3,dx+3,dy+3),fill="#56BFEF")


def frame(base,control,t):
    im=base.copy()
    d=ImageDraw.Draw(im)
    history=np.linspace(max(0,t-.35),t,65)
    fixed=np.asarray([rotate(control["positions"],control["rigid_spin"]*ti) for ti in history])
    moving=control["solution"](history)[:8].T.reshape(-1,4,2)
    for k,(cx,motion) in enumerate([(487,fixed),(1427,moving)]):
        q=motion[-1]
        nodes=draw_bowl(d,cx,q,motion,k==0)
        text(d,(cx-397,388),str(k+1),86,INK,True)
        tip=project(.48,.84,sheet(.48,.84,q),cx)
        if k==0:
            callout(d,cx-135,282,"Relative equilibrium","Six fixed separations",nodes[3]+[-9,-13])
            callout(d,cx+206,321,"Co-rotating potential sheet","Fixed shape",tip,True)
        else:
            callout(d,cx-138,282,"Changing configuration","Seven zero derivatives at launch",nodes[3]+[-9,-13])
            callout(d,cx+206,321,"Eighth-order drift","Positive eighth derivative",tip,True)
        inertia=np.sum(q*q)
        text(d,((96,1008)[k],959),f"I(t) = {inertia:.6f}",22,CYAN if k==0 else AMBER,True)
        text(d,((909,1821)[k],959),f"t = {t:.3f}",22,INK,anchor="rs")
    return im


def model_time(s):
    elapsed=max(0,s-.6)
    mark=9*.62/TIME_MAX
    if elapsed>=mark:
        elapsed=max(mark,elapsed-1.1)
    return min(TIME_MAX,TIME_MAX*elapsed/9)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    output=parser.add_mutually_exclusive_group()
    output.add_argument("--preview",type=Path)
    output.add_argument("--gif-only",action="store_true",help="Regenerate only the looping GIF.")
    parser.add_argument("--time",type=float,default=.62)
    args=parser.parse_args()
    control=integrate_control()
    base=static_page()
    if args.preview:
        frame(base,control,args.time).save(args.preview)
        return
    MEDIA.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=MEDIA) as tmp:
        work=Path(tmp)
        movie=work/f"{NAME}.mp4"
        cmd=["ffmpeg","-loglevel","error","-y","-f","rawvideo","-pixel_format","rgb24",
             "-video_size","1920x1080","-framerate",str(FPS),"-i","-","-an","-c:v","libx264",
             "-crf","17","-pix_fmt","yuv420p","-g",str(FPS),"-bf","0","-movflags","+faststart",movie]
        with subprocess.Popen(cmd,stdin=subprocess.PIPE) as enc:
            prev_t=None
            for i in range(FPS*DURATION):
                t=model_time(i/FPS)
                if t!=prev_t: pixels=frame(base,control,t).tobytes()
                enc.stdin.write(pixels)
                prev_t=t
            enc.stdin.close()
            if enc.wait():raise RuntimeError("Textbook film encoder failed")
        if args.gif_only:
            export_gif(movie,work,NAME,1200)
            (work/f"{NAME}.gif").replace(MEDIA/f"{NAME}.gif")
            return
        frame(base,control,.62).save(work/f"{NAME}_poster.jpg", quality=93)
        export_loop(movie,work,NAME,1200)
        for ext in (".gif",".mov",".mp4","_poster.jpg"):
            (work/(NAME+ext)).replace(MEDIA/(NAME+ext))


if __name__=="__main__":
    main()
