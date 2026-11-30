"""Mock of Kimina Lean Server's POST /api/check (format from server/routers/check.py and client models).
It does not run Lean: it marks lines containing BADLINE as errors, `sorry` as gaps, `simp` as tactics,
and answers `#print axioms X`. Positions follow the real server: the import header is split off,
message/sorry lines are shifted back to the full snippet only when there are messages; infotree stays body-relative.
Usage: python3 platform/tests/mock_kimina.py 18777
       then run e.g. `P2M_BACKEND=kimina P2M_KIMINA_URL=http://127.0.0.1:18777 myproj/p2m probe f.lean --agent a1`
       with a file whose line 3 contains BADLINE: the error must be reported at "your file line 3"."""
import json, re, sys
from http.server import BaseHTTPRequestHandler, HTTPServer
LOG = []
class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_POST(self):
        req = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        assert self.path == "/api/check", self.path
        print(json.dumps({"auth": self.headers.get("Authorization"), "keys": sorted(req), "infotree": req.get("infotree"), "timeout": req.get("timeout")}), file=sys.stderr, flush=True)
        out = []
        for sn in req["snippets"]:
            lines = sn["code"].split("\n"); i = 0
            while i < len(lines) and (not lines[i].strip() or lines[i].strip().startswith("import ")): i += 1
            body = lines[i:]; msgs, sor, tree = [], [], []
            for j, ln in enumerate(body, 1):
                if "BADLINE" in ln: msgs.append({"severity": "error", "pos": {"line": j, "column": 2}, "endPos": None, "data": f"unknown identifier 'BADLINE' (body line {j})"})
                if re.search(r"\bsorry\b", ln) and not ln.lstrip().startswith("--"):
                    sor.append({"pos": {"line": j, "column": ln.index("sorry")}, "endPos": {"line": j, "column": ln.index("sorry") + 5}, "goal": f"x : ℕ\n⊢ goal_at_body_line_{j}"})
                m = re.search(r"#print axioms (\S+)", ln)
                if m: msgs.append({"severity": "info", "pos": {"line": j, "column": 0}, "data": f"'{m[1]}' depends on axioms: [propext]"})
                if "simp" in ln:
                    tree.append({"node": {"stx": {"range": {"synthetic": False, "start": {"line": j, "column": 2}, "finish": {"line": j, "column": len(ln)}}, "pp": "simp", "kind": "simp"},
                                          "goalsBefore": ["⊢ before"], "goalsAfter": [f"⊢ after_body_line_{j}"]}, "kind": "TacticInfo", "children": []})
            if sor: msgs.append({"severity": "warning", "pos": {"line": 1, "column": 0}, "data": "declaration uses 'sorry'"})
            if msgs:   # the real server shifts only when messages exist
                for m in msgs: m["pos"]["line"] += i
                for s in sor: s["pos"]["line"] += i; s["endPos"]["line"] += i
            resp = {"env": 1, "messages": msgs}
            if sor: resp["sorries"] = sor
            if req.get("infotree"): resp["infotree"] = tree
            out.append({"id": sn["id"], "time": 0.01, "response": resp})
        data = json.dumps({"results": out}).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(data)
HTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
