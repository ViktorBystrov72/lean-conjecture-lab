// Output records for the untrusted search. Each candidate support has to be
// established on the source polygons by the Lean checker before use.
struct Action {
    int kind,arg,first,count;
    H line;
};
using Instructions = std::map<int,std::map<int,vector<Action>>>;
struct Event {
    int src=-1;
    vector<Z> local,other;
    Instructions inst;
};

struct Writer {
    bool on=std::getenv("OUT");
    vector<Event> events;
    Instructions edits;
    void flush() {
        if(!on)return;
        for(auto& [owner,m]:edits) {
            Event ev;
            ev.inst[owner]=std::move(m);
            events.push_back(std::move(ev));
        }
        edits.clear();
    }
    void refine() {
        if(!on)return;
        flush();
        Event ev;
        ev.src=-2;
        events.push_back(std::move(ev));
    }
    void record(const Cell& s,Rule r,int arg,int first,int count,H h={}) {
        if(!on)return;
        if(count>255||first>255||arg>127)throw std::logic_error("record is too large");
        edits[s.owner][s.band.l].push_back({r,arg,first,count,h});
    }
    void send(Event&& ev) {
        if(!on||edits.empty())return;
        ev.inst=std::move(edits);
        edits.clear();
        events.push_back(std::move(ev));
    }
    void write(const char* name,int start,int end,int answer) {
        if(!on)return;
        flush();
        std::ofstream out(name);
        out<<start<<" "<<end<<" "<<answer<<" "<<events.size()<<"\n";
        for(auto& event:events) {
            out<<event.src<<" "<<event.local.size()<<" "<<event.inst.size()<<"\n";
            if(event.src>=0) {
                for(auto x:event.local)out<<x<<" ";
                out<<"\n";
                for(auto x:event.other)out<<x<<" ";
                out<<"\n";
            }
            for(auto& [owner,band]:event.inst) {
                out<<owner<<" "<<band.size()<<"\n";
                for(auto& [k,codes]:band) {
                    out<<k<<" "<<codes.size()<<"\n";
                    for(auto& [op,arg,first,count,h]:codes) {
                        out<<op<<" "<<arg<<" "<<first<<" "<<count<<" "<<h.a<<" "<<h.b<<" "<<h.k<<"\n";
                    }
                }
            }
        }
        if(!out)throw std::runtime_error("cannot write instructions");
    }
};
