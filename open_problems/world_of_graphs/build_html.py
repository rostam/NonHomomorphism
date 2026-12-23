import json,os
H=os.path.dirname(os.path.abspath(__file__))
d=open(f"{H}/world_data.json").read()
t=open(f"{H}/template.html").read().replace("/*DATA*/null", d)
open(f"{H}/world_map.html","w").write(t)
