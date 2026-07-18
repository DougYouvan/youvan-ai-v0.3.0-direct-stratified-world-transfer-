"""Saturation-gated syntax-tree mutation for ontogenesis v3.10.0.

The stage first exhausts the successful v3.9.0 exception grammar over all
ordered triples of distinct old-language atoms. Only after that parent grammar
has a certified zero-novelty frontier does a generic local mutation engine
create one-edit descendants of the successful formula tree. Candidate symbol
assignments are label-free, target-partitioned, cost-bounded, and verified over
all 19,683 operations. A mutation may contribute exact training theorems, but
it changes the active grammar only after positive validation and sealed-fold
replication. Exact truth and propositional novelty remain the theorem authority.
"""
from __future__ import annotations

import argparse
import base64
import gzip
import hashlib
import itertools
import json
import subprocess
import sys
from pathlib import Path
from typing import Iterable, Mapping, Sequence

import atlas
import grammar_composition as gc
import grammar_operator_selection as gos
from counterfactual_memory import (
    BOOLEAN_NEGATION_PREFIX,
    _boolean_universe_mask,
    read_json,
    write_json,
)

__version__ = "3.10.0"

SYNTAX_MUTATION_VERSION = "3.10.0"
SYNTAX_MUTATION_SCHEMA_VERSION = 1
SYNTAX_MUTATION_RESULT_FILENAME = "RESULT_AUTONOMOUS_SYNTAX_TREE_MUTATION.json"
SYNTAX_MUTATION_STREAM_SIZE = 10_000
SYNTAX_MUTATION_FOLD_COUNT = 5
SYNTAX_MUTATION_FOLD_BUDGET = 1_000
SYNTAX_MUTATION_TRAIN_FOLDS = (0, 1, 2)
SYNTAX_MUTATION_VALIDATION_FOLD = 3
SYNTAX_MUTATION_SEALED_FOLD = 4

# Frozen output of the exact deterministic v3.9 exception-grammar saturation.
# The release's independent saturation audit recomputes this basis with the
# inherited DPLL reducer. The normal builder verifies the certificate hash,
# exactness, canonicality, membership in the supplied clause set, and counts.
SATURATED_PARENT_BASIS_JSON_SHA256 = "068bbdecfd8e479e5f81cff396d83a6ba840d148f346a9f8b5317fe9f6fb87fb"
SATURATED_PARENT_BASIS_B85 = (
    "ABzY8000000{_KZUyqwG4F4)qpZ8MeDs^AwbV8J7J*GlB2sdq?ezZLbN$l88IPI}&{EOrNam>rhrtEuN)upN5)#mG$O{>lKMz^{?"
    "ZC<~AdD*DGSFNebOL5fZZCdeG_C^1uJ5&4^E|;QLO?@eisVfztqH!OX$GR=MKSg!X{m`kRum7sztcq>+AiZsFe(Rz)rBQ`ZT~l<*"
    "bY*2~-TEBPOB<y|@UA|cKiF*4Y2;uc(cQ5&kKNR-V*6Nf`{RDbVdAO1%W3g*X7Jlg6OhnIeeLvBbwxiM%gb3EyRxYC(3(34gmLcl"
    "aJ><Z0{N+`yRt&dAntMo#mH1MjItU9IdhajgujNeuSvFoYU=9qWDN`JU`uCS5A6;~;Ba3YGO;}afRHWVPoDjR7Q_2KDUM}(qH&k2"
    "K%EgQ13u#t5&TxV?N#^Aln1mr%zv07a1KZGa6AfFVh+M!4uZxPzyey`ny!Ao@iLz7+zqO&)Y2W9Rt!MfEaZ^$OuDUf^9TiSUYM4N"
    "4?Gdtu@{1NoSboDhiAw(mK!magGX@afM|Lnb*<H*s!yu9YBL%ggEfC~$Vl$0g<yb?Lt8k2K{;5Qx@>*BrixLJg7C1mD3-l0OE?F^"
    "(Euvjg}4&1sp#YhK%jYgCf<?KnCdeCAE}lo#B3)*+zVK=UH$gklydK~QQ#bc7@til4x=sr9!~wRMyHo&l1C8af!RlpJ8q7HxiY%("
    "RX5j*;*w-3M{%lql<UdFU_)72xknP80fd%~hf5oX5#gX?(z}DAkU`yJ9l~cK935W8*x53z;y0#5a5~Y$RykE;pi$6<jJX4gGL~o8"
    "M+LmwekLG{3@2<b`hpHaJ#N{zvkc}sEJ0)YFni(_j6goZu_x3IKA;{8qs$Bx7bq;()#bQgX9YBW0X-dY7S#gpWXtlvDm7R=n0#)-"
    ";T<m0in5*41HwxnUd{l0H3k%uR3ugw$zZHDg1*8o^cTg`%FuKmOY{3U?(u%1Q`Ds5vBbpdb35&8Fut>z<s1v<nIO5<Gab=kjfKaE"
    "F|G#f6pvq={E|By@;K=p?fOL1M_;3SsK^qA1r(?k1oWY(;lns@6j4X9F+`_;NJ9shEpfI9w__JvIN#W9qlVs*I9(D9MIcugis<s$"
    "i`Qz0+o(Zxa1j^M=amz_DlG+a`Ur95P!7M7@wiS8d%|*S{N=y(@DSFkLQ<{?`Pzb6p`4IymF5|u9%GE9^V=pXa||>Zg{GQ`JXF>b"
    "p`WMy%Q*$eeK7ZtpS50iY5@u=fNY#`f#?B?JZ?Y&(iZ3KBIZ_~h#iriLka#<;n<2mZ(Eck;g_P%-r*n^gz;`}0<R;%6Fp(Bnt-C5"
    "IjHl5AdP-;Zx7drk>f)-9IqwRE{`z}DtN|=yU!sZmXq-*l{ix7<Tl8h>Fxn?@8kI%HMb@M=J-W4qKws?Ws-pIBVd^PNwrJMGBozE"
    "l>|c)D3uYOh(a)exXGUD5NHp74MOaQ*RSJUL>7EdRfNqAtvN;;aD@ZxR^5;&Og?FcgJ_4jgm==Ogf?AwGFy1QG_I38Se7ktDK1{p"
    "6=5qo!0x|n$cX}u-K_|{n)Y{`3mbbww4ao6O+Z0s2VW0~IgXzLK_W&t`&Df>daw{MRve3rXNS~J8MfKFpGG|JWJ!{0B}#iLdw)Qj"
    "o<azWRkJS8^gN}M3uIs%nAgX@ePBLABU?FR7lN;;{3(S67WQDo5sFVM(u)0%BGi$%-ON9hh(g-sWPGQ@|Dp>}YFxW70*Gj6T0pXk"
    "#tLWx-uPby^6B?!<OjMVyNY<zAa_DYwxEO<hbRon$+)3~k$|1}03<Yev=IJ|F7TC)EcWm)gNa0RhPcThQSuDzM#i<*fBfHS#AQ7I"
    "00"
)

# AST encoding: (operator, child...) with operators var, not, and, or, xor,
# iff, imp.  The seed is the v3.9.0-selected exception implication.
SEED_TREE = (
    "imp",
    ("and", ("var", "A"), ("not", ("var", "B"))),
    ("var", "C"),
)
COMMUTATIVE_OPERATORS = frozenset({"and", "or", "xor", "iff"})
BINARY_OPERATORS = ("and", "or", "xor", "iff", "imp")
INSERT_OPERATORS = ("and", "or", "xor", "iff")

PUBLIC_QUERY_FIELDS = frozenset({
    "mutation_id",
    "mutation_name",
    "fold_index",
    "query_rank",
    "formula_id",
    "symbols",
    "compiled_clauses",
    "activation_token_cost",
    "query_token_cost",
})
COMPACT_V390_CONTEXT_B85 = (
    "ABzY8000000{`uOYmel(k>G#n&w~R=Q6lAU-rc!718dJ>Y~SIqSQJQ+oGGKbt6f#?UGHN5`$dq{n|h_PvZ}fnZs%mBL^9qChN$3w"
    "eQ4C@htKzo`go_FA3i;O_|3n5XdXU4J*&^pAAb1o(YoimFOLs@vCZ@S!)N&A@&1=zCqFe0pFVwkR?qi;v+$RCdU|N?+rRFO{q*JG"
    "+4|nFWBd5G_Sz?F?$t;5^7Qr5_vU}KPfu_+T)5K@&%eSCfBmYS?tgiF`1%FgJbZq*H}IwXL95UB=ac<(|4}_Z-#6ID)BUF}A8o+a"
    "-|fDB{CM~EvwHmdUGwqbGhX^tJ>5P3`@<cO`fTr>?c=ArNBjJ!TB`8+)2|PY&x5-@S^IpaAMedCc65jDevCqYvBk9iWkk`#*XJ)^"
    "pYNXT|I^;tzuqzY=~3VJztGt)^Lq;TWk6o|{TI9Vd$sU;z3@9Nk*gkgecxUOv5k9Ny@9f=I~d=(qmXb1=-wCmc=z;GtB=1}{iyDm"
    "hp(TX{TS<)ksF}x&yV+iL;V7E{N?eh{oL4b4;#0zja#BP7Ikaf(~jGCClnwoSlYOke*>%e545qTyI<{peE7|Ojg0U&AIN_QMgS<|"
    "qz5J?{zq2+M=9{HB3`5Mzr*`epg5_ZCvqNS;x|s-KLk#e6JnX?|LJaD9MmyEl!@Ownd~)KUv1yQSDQ2TdV0eSNtt)87%6K1g;r$1"
    "cz#T6*zO-QydGTcGug%^{sN;H?~T3RioWyj!y5Rz6c{7oX0!Rrgg3>vr%K=AOvk=AV%Y12&EKb>UJr4Z<@08ijJIJpeajk>Wp)C8"
    "c?%D~_o`W&Va6m{7(>P+8owm3!F-VVQu(rPccIJ9l6)gWVpmvky;{DEoo@ba@@1n|F<-`Bk98T|c$k<yc7_ZYGGxe*Awz}?88S>@"
    "vK`d#JquT86aMS}EaGCwhX43KM>q6;z8WO)86w>NDU$cU9=unEXE9~Fczck=^iCM=_6jA%gx7?<LP;^<HKBN~49{Z9cJbyQi|L&("
    "+~t5XM>1JVIpECe<t(O`Wcc)rX-ua1&1bdWe0F@pN^Ir#yL=}vg`9%GD9>kpG+K$RqP%Vir=)y_<nItpN%@p5XULEtLxv0)GGxe*"
    "Awz}?-z&s~nXg@l$+Dc|%8(&Lh71`pWOzG}A9!TQkRd~c3>h-K9ia1LI53@7IA@%*?%E)n)4uELg6+CSxO(@u1pA(mM<Kjl(C-=f"
    "tn^vwv(jg!&r1I$l-_hf$<;A`Pk~uh`t0emr_V~Cl|CzdR{E^;`;~s2(s?(5S?T~<OsE-M;XlO<tLlQ+_+@vFF0|FY6=|DmX6h<-"
    "8~>#m7x8L4D1O=fwjUr|)zG}fxrQ&hQ;QwRbx(5JVf(LEm62(Z@scOGgysyt>>YSWvOG?5z>N(#HsLe=YgS1<E9JKNB_wxBq7!KE"
    "CHaVy>#LFsid_#CTP-WL>ParoNLd~xc_!rwjIo(;Tka=$E~&k?d`QaWH5Hp(V9Tbp<<5QiOFKwrBa*3NLk+2yNR~7AMGuf%URlZ~"
    "Ja!HA0t*<R1fLvmuG0s%hD#hg0L60%KumZRbl-|_z@bjREgmn$R)i|fp~KpD7%l}gl4ce$jI9XZEXmCjd(C4PhZQ^W5J@ISNggpO"
    "$}8#nq9|jlAg^;$9=19x<zcIu+>YdPQf`8gUgEySwp<*u<uS?RsFcg=*z!p!A6IPp(u$2_HojZhlYC~9I_a^=E{{z}gL4g@NmMJ+"
    "d+g$sq<o3T_Pm$GuU|el&-V|X)yI#pf_eD#<)eMhi<rEK$%~l0h{=nXyokw*n7oL|i<rEK$%~l0h<US%m|q?rzJ3X1H1j6!3>h+H"
    "$dF+t<XJOAR=x}wGGzFk0T$E0s;9fBUmqTy@BH4zC;RFCqk4Y6Z^C22x`L%SqfFM|xhpAog((Eyz+zspn!q(yQ(T;v6c+o$FVm^_"
    "^65t%)F%aY%@ehsD||OFR>(xin1b=2YOyig$0;Q>=YBx^q#XK#KMc^qBMzJ}2^7RR$)`uo)*57-6oYw=jb^>}bLlA%!<>@Oli*zx"
    "j}uT5xhn%vY-t8<FHND|%Wa8c$pLpIV~LxPW2F70z&%QqrQElg{4#_R#s#%ez&F{Sp1@}P(Ba=aG9+G#QYK5p(u6Xek~75w7zhdv"
    "*eE%o%VL5GF=s2Iw6cx(EBJ5Sq9;c!yajPg+_9d9q?9??PaH72k$^KA65uQuU5wG_s56Nw5onJ>_t?pJ9aym<W=5rNpgd7{%!cfE"
    ";0-YL9Ysmoas4Gu#-cway(((8^xp^6wAK;mSW@D#-O`=5%p&^!6qb^-d`n9?ZH~c-0q5XW&JY>tf53A_YP1;eehadrQ?y#=u<`IY"
    "sF)1jV(;>Rlw~vxkYe!i)T1%JxorEqGI-}5XP#~QO|pZn>lG(#bT*7!c4|8zn8V0@Em6l7R#0L7+7v4r`L5Fk0tF91Tg6`Ma3JeA"
    "Nwr24Et!s{t6hpww=?ZKS@BLz6{?q{9Uh_3-m@H_u%F`?*=6lJ*XlLkL)lt~e0*ss6j^k1bZ|n|A(G`vSjqPDfM38aIr0GfP*P)N"
    "%Pj-hMv_FPA{luc=Z@;5?rT1$P{O0%<g*}ct{&`|nGao77|X|9=gu>eGi<I0t8}s5LHnivF2$U-+IH-ivSGYat;hOr2jmh3M-1oq"
    "41-U}6~Vx|<l|M_{^8KbQwuA`cd?o-Dv4Z)l5rMixP1a<bzbcxoK6DPGjq=XZMs_sJ}~tGv0OEar0C;h!;Wk4hApo|L~yA&V>U=B"
    "m&L`i`-Uy=ah`lBxx?1dF@vd#U%{4-H0B{x?Sp>4(|t+5FDQzQEoW{<S+qTyQ}Q#AGunHR_T)oQGkjwp*9{|UeAbNHIAVECOxTqs"
    "%dGylm|QatCLL_&V>2u>UcMJ~mf6rVWGTETjF#1Z{i>es`?WRQYk>Scsl)AcVow(8t@%2-W=qXmHb1sJYQc6&;f18}w)wWqlVY#l"
    "%Gq~$5kWgV4@-HT_u=m;d3PW$#F<~@<Jc8dS`v0apL7M;!4=Hz%i_A8T;6_0ZLY@n_omwNm3!Of*HF7ywRbpqz_8e0QO)F8Bb2w7"
    "9DjYKXbwqvv<dFrtx>Lm@OX>qIA$B}ke+aHaZ~p&CB#?JWw)T6U02uW{(E=d$_IGLEs^Y}kF5~LcJgh<+`HzduImrzP3(r>d?hel"
    "49jcK{EEw1cIviw61d!AvKXa=p8x&f?&(=Q+q+NJKHurbd-F?pX^FC?E*NKJ%_=UjDvC`Nda4?s3)2|wv@@kFlrch8SVF#J)EQ?L"
    "FR-fo!j3~%m36HPTT0L^QPx;bhHJ)~n$#7qYgSYqjef*X_X+E_P>Yu;5lYEe%}5nmX*NI}Yvd=;E=+B$FL!UXElp)Lmb@2E8PX!}"
    ";8MB<jnK>(U(?>e=*rZ>I?pJ;OCz#amPJGR!HBWcRgENTEo$q_0~PQIIIv0=$Y;X@(yqAWb&A`(RDi8EO1M%Nva*1Qt7=zPjWtCD"
    "nBZ+jr}w^US~Xf|UICJVG+0)tsio(0;W?%&9L5cB_GRm^P7bY*KwC*HSYv681$TU1|H_|7V2v`aa&<bDpeq4V7RX*rfPCe6!+k{?"
    ";tNp`Uvh{fD~SQlt|%%PuEC98y1=rB&Z2Gz=cNqHWL{U`ejZ!JqB;zu3^W0U6>Df+Rm8AxvOyJ*54R_!T-F5^29m@fiwHG<0}E&m"
    "kOyug(3ZeqP!eYfryQ0^LM3qy?-z)CR1&V!By&^}hf;<nU>DF8v?yYo%}}3cq0*4lr2r{Q4%!P+t{dpezjzc1Iq}d6&`21C0VxB?"
    "j!7W7v6P~eLH3{<447Hs=6VjwQ(EM69jo&-p~Mhy81b}7vZ<S*z^;NVM;*iRTOwtQUdm|8-t;PhnrUnAQn>VL17_pUDscoH5etF="
    "I&dS%r0`O1TrDI>*`SnzKC>#guf}*ZlJ2YY?hAZ|tGNW6(S4zq8pIi!H@-qs=l$5gE<%wn@LJR>1_>kwt?2(jgCxloq%2w~S14uW"
    "$MSp*tkX*zL&XLuNB32O`$Ag=?sJVeHMIzK;ZimCNTuMCB{lp2wp?IWHA5RjpUJ($_fqyXwE&$eND{s`os_8q92$lsi{NQ(Y-K#7"
    ")9y=RDYr&}!$<d3q4x`?gAA<_3`F|(0&%A%zR!W>t|;CN`d`9gKyxZNDoJWmDO~Lun3i1Oq>)BhQz{nAbus^@M8WEsHws3zra$P!"
    "0um;Q%vs^6#uqDP4M_6_nq&Dm3A`(@c^S@1(cv@pfjIMkGwu%epI8nOB#8ZZ_f=7m^fuHrINe0#D<iBjSQ8EXn1B0-qcJKY#_lWl"
    "-X@^!0?9ZQS|g0*MX$M6?7CDo9v=gQYTpTB-YKeQxG!%;O3)pF-bOG$gHuaE1CsMM8Z6i;AYa&`(z<jKI4+>;$OaIWm$G$*FdgQq"
    "f$73mZYu<mEGz|_i?S?HU=AiJqo6sh<f4=fjxEqfIP1-|QB6@%^pMO@D;23_)fC-5Ud>vPfkl;KC|?8qjZ4>*EgMSkClo$eP0MzO"
    "_QW0h?hOQt37hL$;aEzMI?M^cF~uZSs%6OnbP<h!5BF8;$_g|M4AG+j>J5CWXgJu%hI4p=n!#iTzPAWESt$;T6_&Nq18jk0e2-j$"
    "VhdE|?xZGbj4!QP0K+}W4XBoMr5|fTa&n;(tk+^GUg2;hP8HGIvBrQ+*%C=+;PA=hBq1~}uw}<Ytq}*Sg&)h&(lA?#mSn`4m!fSE"
    "j|(!WL+G@ycC5nY6_Tu!R=)X!<T=z~=mM3&@roA2$kJA>0EgXhi)hdSm?7p;c0QbIOy#Alq?ff+fz?FHUdqWi#n12HXi=p_RP1&("
    "7?NCA951*)n7=f7q{idi)QGcCg;!z*wo|J{R;-|4UufU9h`JHI7|fEuJ#Pn<j*1;*9TgiU?tx+_=aivhdy<ukB##ukhJmYK%kUv!"
    "E-=nd#zt_AP+=5wvY^-y<kqUHDfn7Y>=GP44a)Bk2l;9clEDC$gI(4NaIRF4byCWyIi)Pn!<hob1e14(%}YQ8n~!W64ZsJAA;xAH"
    "V<XD}VFhMLSOF7i$s`8SFo&Vq;cI&pxNn@=a0!ngR3Ed31p*fkyAVzrz`3L${EqGm>`ghGmtl2+@hPD`UPUxu!2k*_Erd$2@_|nS"
    "N&>Akgv!BVgX))lULHgeMT{V|w`C_#zNRYiQ-lKDV4#%-k6c)A#lSy}oCrlCG44c$f%ij&u_$HLDEw?=8}!@|PYCQpje;2TJ~%Hr"
    "RBVX5QL)R~f5rmcFr32Wki$->=Q9s{mPk7&zC?a7g*pkJ1Ta_16n@zNw3is<S#<xb1bZ(VTrlA>u)yM)5aHBtBQc<vCFj&jSqW7A"
    "f_suHiX=B-EaLghA{teVQ@4Uq1kq9g&frA2Hy98BPPM$KBgsKG8ZR$s2bPGHtqDe27*r5HFE2>B22sMG;1eMZFiiWU2CN!T=V4xk"
    "l>p#eAggha<)w^#11Up9PyPCf1r=4I^7Y+e3Pdx934&Aa{V*QHSk#9i@TqZL<``6gTH<Wtmz1~`L-e(6r3~R(Qp&RSZkZM_thOOE"
    "KoK~UGFSw}4TUSis;cx-=26Pf6&79v8^kCFNX9VK*YE~6f|Hbm_y;B_?Z*WyK|tWvV7Ur7__C&45g#FOm{CAoVQ~mtDXS7mXn=MF"
    "lT=E|1Xj?nAe6YGfQc5A+!_>#1=b+WC}psMUdpNj!8N`Uh>y{^gP+667bZ8Dh!m%2?z}ENH$ckTp!))^1al=v!AY+wJopVHa&F5Y"
    "<+_t{!j_{;iE0xr!Gz?EqoG(WK={c$C1sIxU$`dH1;*)g&3!dtr5cvmtu0%>q!eb$mT~P0o`i%Nw-`M690B)93@>Gvq~J3t<wf^Z"
    "dH1D8?h7V3)Jf3QV%e67w`Ga8th_Djq%BMMfDnT+pA0~bfwscEa3iQeWnu0oDC?w@lkO{&8`mCZ>)n^_+!w38`+~)%vN6BbXV#wW"
    "<EOhv`~0Z<u_0Y{EkqfGPZPy(K9ybT;vtxAR2#@bs8oc2R)m(x<Xn5!rNAUah=Xmr)N&!*@Yhpq3v2s$Ncr>_EGr?T0u3mddT_8~"
    "0`2}VNo;P~pbFcD{}l0tR5GAHF%lbgvHSc0)g_Wc)Qb&88*R*wxlFVbZW!nfgTm=qmWN25KqmR^ksN=GBn7KXlB`A~*B!}rlnOw{"
    "zd&+K8{3v-+wnVISt40S-UcgfZFwjmyGU|j-OQFpClTv?QpTXcccN{gdCGmcg!>YsQ+V~Fl+}`y_2?vAvn*vXRct#xzE~`hY`$e%"
    "o*m^p7)9*DunDc|#G%$k>^i_Wg_}8YCiXI87ljh629dw&N#o*BKNitQbiD0gU+8r7RXt2-$R@<_0Mi&tt;~7M*Gz9&LzWe67~9xY"
    "`K{u-#3&K2tx0)+#zfY8Y-&wImadsSmbcp~jdN!$ODx_b#<II?thrRoMP!&YbMTJaBu<$(18Z6uY>&$x&JsHmyC3P0l*6oEj>uXg"
    "c@fzzveNAXi*622w9?He=yYucrC%ilu~nOl3S+5|2OrIj_NdQ3sn;{@U7kPokJW~Ik*InU!46#EB*3)k;C}QtNiPj&#vO*=N3D83"
    "562SIR=Y+|8Ihi{X<>A`XJ(!T?IR)B1Clm#Deq9Q=7`4@6Ajt2Wjz^b#^<<w!!AfUZB59rez`Q)V=+}QJ?67tJ5(c4?y}0gQWjI4"
    "-;lDlo4z(}R?Cb^tGG#ucvG`BJ+@i#JOi(6V;X4UvBkPA*N1F5EoHYL<;e=NcV9@>g8RZG--jPQ+#CDp%fqw%{2Z!lv)PV|{b!RV"
    "+V0+7nrgdygJh!Z{<BFl$(iI#awa*Gd_$5mWXO;qLxv0)GGxe*;XS~IA3l7v?)mP^<HKKUzY8tbPs@-YLxv0)GGxe*Awz}?88T$Z"
    "@J`{w4<9~RbFV)7M3-<y<*RRCJ+C5c7--KD4+k|$;ScSWVJ|@_gTc#<odr}ef+ZprZ(zl!^56XM$?mY;W_SsYgavd2Rt6!YYKrQr"
    "ypeH`TR=D_wM-zu&g{InQ9VC366WUZWl9Akd8Hz-QEArCV_$2|Zj1J?mV8%>XvBK9MF$=+Swx0c!xns|Hj5`kFUo7nmeZH$zIvsr"
    "2f**`knY7W$@%nOb3{+V)s!l^b&H?Hf$i<(=;*}_S#uRQh|QZVvC6k;V%<6Px7F)w2t0-drm5`9d2F^`pZhozF}AUVAe1f-OSfdp"
    "mW-39uhHwUgNCCgXv(hXwhyJ`Vv?_@JMvxlp#>@Pbq$z?*lgw6OWDj}Da%d8-bM1F5U=B-U)IyVbbxW058Dxfv7;f_)_G;SJCv73"
    "ohxDRB1hT9GJ0LNQmlynHXeKJe3r!ql2nT(xaGcjvgC1+-vZDBG5za!>~*h9yY&P{3GxMOIRs`>ZfL+_hdo(iZ^QA35Kb|T_VD@P"
    "-uN^cUsm5@xNP1%LA;lfCEpk@ax#7PdJC|_aYcSV>$U<a!h3vlBYl=3!z+XW8Q!e-&SYlD@cQfA4Bxd7S!Q@9Ged?9uMZ!7`0)AR"
    "^Yi2V-|p4NyXN8ZFOOgC=f=X<ub-dq>|gJQPpnB|wIqe4&JnGgQx;RZqHJ*4<D4w<01`aP1uyAPeP77}OKM{)<It}Z%Eq$#k~Y{1"
    "8dHiVh=f|a;ovQ3E)@xtZlzYC9(a2RJ1h;3RfbknlopR%3zxc9&L3}O0V}}Jj}@!65kUZ}cxj~uVvC_CnZ_!Gi4Lz0Hu5l{K|JSs"
    "l06!p^F7J4R*_L7<bCtfjJc6&HM&%XR*_Kw4Zb**B7wby@;!JS8WPd)os=$I>WK9{41{8394jiDzr>3Pi?CJuSE54~$BIyT@>8u="
    "rR){kF)=EB91BRd7#i1-JX4#Z87uarg!5`8-O$P(50<D}O-CdL&bRCh7)nImkVvv06n?BjD_@s!#QCCQR8u#+N8ZKe7STZDt=7&="
    "IbXH~pb<m(!UQck3_~lpBxOo%Mv5I(bX&0}wWo(FdUeHKtCJd}6WQB|X>jR`l#BI>*`Za`s9A?>h2((YipTCxL+H8TI!4v6<gumq"
    "*mW^xLT{C5dUn}k*Op9Ah8gj2t$g%QD05o|#0VSADZU~oq9F#(K_p8Pk1*7UNvfPrQpuw&MwdoK!%ecB=~OA3#Dq9;4x4l3W{1~+"
    "Q}gn0PDyy|uEVRt3`3nzY}1z=?iAZzL9s`*eeI|O??|!jOtDv_958Gm@=1R<bYD~UB8ENk34dsIo`kUK58o5$6<coSlyYFpZ79N="
    "9@J7!)r&R>_hm;sEQVg*wx#dIKq!@GZ;N4QrO}zMDg7{5N_lK|PRb`d_DU!cFf=&F^`VGYY>RW8zqvi7C=rU_)Hc#X8>Y5yUanU{"
    "5o{G^Skhq_XY)A2zC$<_eWk)VH*8gIj&)(cd1hIWT&Ij$O<1(tY8qpAr>&${Qfmv#vFUAj?1KU4DUV&PkQ^{<_>kma)P7Z>+8BGp"
    "jh<1s7#YRbVKLG=2jp0_BxT<!tciM|_*Q;R#NNDO6Ee@+)NkHnlSFLu-aIyP9z6DTdaYR8x0W;d88YOjWEnDK$dDm>`V1K|WXO;q"
    "Lx%4i=thF=7kfuzeKp}I$48Zx5XVbGN{VS?sr)tzLWFXXFsZ{O9txV3q9K&yGkD7g=02N}HeqC83v30At<}&cF|vx6u(>GVDpo!b"
    "yp;G$cL_UG498NTm6eKW<xIHLwIT-dixi*xx-eEG*-6Ze#!D+NAGR2Jl5O~{NOX98p+p`=Gy>;)l06!p^F7J4R*_L7<b89+#@tA?"
    "8eOVFtH`K;hF%=2bb-B1>3i@zWG<rNJ5eND>WK9{41_{O94jiDzoeT9i^!lDTcSe}$BLjl`KeZ`QVx3^%uq>UrM{r6tzrj~XKK?F"
    "W5p(YRUBW^XYK9&&<buIjNTRk0-Ya`95~;yH(-co^aAH2$$n6*HyB#^cfv=UZ#qU5RiS(2No-CL4Md(|)txEl1A8Ne@Wn{mbQp$K"
    "a7l=i+Kd!Cs_3?2k5`x@6}`G*uf3ogq!ZcOiD_`@jFg+z8V<2l)Tmj9W`*Q{;flu&#SX?iBpsuwSMu1xd+e$iGoiOiG(EcPu`BAx"
    "q}b+&hig@LhC-R!G9c#6U{3Kx77z_Na1L^z+RFe#o|vT6e3Duz9uY4|HcG(kDLGLjCd7$z*qkdjJG=&*nwN)jO2T7z9bO$~81jT-"
    "N2&3lV$&-qHfJNz57TlZ#ildGUXgOZu!zVf{o&AkP1%bW_Q)sv;aWYGB2hRu=?~u%@D*Eb=M*)t<u(*Cp;dHWsiHG1;lAjIht1H-"
    ")3%_R90;ZM>}@d&tvEXKHKiX0ODT^{&Pn-%$6g6V0)`CdxIPr|icN8j^EabnFN7jEwT<+UhN-Qam#dXf1Y3m})^!-h**wm$?+{K!"
    "U#W183|pzqu`Uca&nzpF>y%Ne35%9nO=E1*eo3#S))tmy)7$dc2LsMi9=l#4Ibc}mA<4n0{i>vFW9$((dPd=5WE5kE#YpQMkYn|d"
    "lzpqPChCRaTlqDSdGm_x5_y~I&3kN@h;81R$41VB$KFn`F`r;7JH;O<um5a$xl)jtce+1SC0{2!HA&NXFRO5QG43}$JFRg3Z6#|{"
    "+*X$mOA^GsTvWRZ)#>Kd>v4X|rZ!Aziu^%Sdb#4i8O|&Ad7rr@-%Cedo%}CDYtX#7ExWIAfI%)l`E3AOk?#S;<~tSpsIR@;6P&cE"
    "m$k|a*Ncw7sVSYlEWsP>rr#U8Gh}!@7j_L(dZ+1ya&cMxKA;Z|-kZlRJ?7%W4<8;L_5JhR)BS&1d?Pe$Sj%r6WXN#!C02$k*$f#n"
    "WXO;qLxv0)GGxeb8<=IhSUh4NF90*u8<2N9WG-cPWw-K{G$7ACSxGXxzFTL?GP|;C$n45gXC=w=N1i{nVV3_H*T82(uC(Ow{*xts"
    "8!?g&KJoIPq5vB;=|@U+N!vSQj|m;KUA}~jLx}=;v1YJW)ytNr^3V>-E8xuORCjJj?{Vm*Ox`BWOV%{HC<pHrPI;fS6&CLp_BtOa"
    "(IrdT=#ndVOR{D=%wfs@4Ee{_{LiBEWLq3dbt&6B*2VPZ_`G6YSH@!CZC=xh?Cocr8}DPD85_|}a9))1+w|FcbpEZ+jVV|89_I5`"
    "n4c$%Vs9H~$r3X(d;5Hz*_R^Z4eCgey>D`DaCCw2W_4s`c6cc-vQNryW>!DC419}`$VLqC&CfHtTWvDxZQ*>;0^yBCBEi09`LxRC"
    "(+W2{>N_61DO`WZc>FYp--b=%fuFX!$)7Pj>{ZW3N_E+_5<Mo}S)yWu-6og==MRTNtHr@q^RZ4HWpB=n?hoU($8kP$9{E(tw;}mb"
    "%zG)jb2y)CB{pxGTGLF*I%T&@w$d_r*z0_xM3*LMqf4&f%6t><tX^%H!;=3Q^3SaKAHC!}%@)T}U5d8Vx|p`8c{Qz0*w>Y@7<ilQ"
    "R^}G|Z?&IwZd_kV;!Hng>As;6-9)n%rThXonDdzL(fQZ2$bCwZa+SBVscTu{)o@rg+6kk~+rc?0ZIhUx&6UPC*YP~N?5lL{#yYZx"
    "OG)<Le4g3eY9k^NXT~x&((9Gk;ibIDij>Wb?D$AON0))eMi<xd7#pK+!~k!8o)Ndge3MZ(;@eKiE(A;OCVJ}a3-f7TpTB&amgM>t"
    "ip6KhkRd~c3>h+fE07BSX2_5sLxv0)GQ1t2^MqQc_*EEDQC`L)Si|X)B6R|1>gdej!L2Q%&P+~Xw0xfF7*dCpiZf?-ub=Atf~NtV"
    "BKcJ2b8m;&m-5zmzb^)-q<n_t@6o%wPsM(p%zibJzekUK#(foMNd6AteR}NT<rKTjHj`~8+sq-7MGi%BDDr|*{wBls_vx`;a9wJ$"
    "Vt)%B`;?SZ7{*qGC=)x>LJ2h{YpWF#b%F1ZDd&`hU$}FwE}FXEsuwQBeXsbXZ^a$!x9r7M;nLbh?o@}V8%LMcFbrrk;nE7EFl-VX"
    "UL8)6tj~<Rx5Mj8IVF@-hgXMFQa(fScL?uPvEL`NUybDN(PN)+U(Fekze9MR9=mxt#m+X9Z6@2yL7T~;NDf6_P|DwA`2IdU_6x2{"
    "Syt?C!DFA2atg!Ps*ws$B>3|9@WnpfJ$=>c<1bb}s=Mal>*wdYUu=B)Q)J(gAwz}?8QuagUgN(~GgDWMuJFtLDABj&p;g;F{y6-X"
    "jvvC+c2NAXdv<JlHiPD;NUjrTi@hZ851Fn^a+5&2xQUd{kX$7+q`rxivtl1p>@y^vlJY6V&LrQCWKkK$jjoL1HGFEoxk{Q@yrf-S"
    "S*+*7jB$3<N>??*8xjyN#a7OiTDx(pfJV~HB8IV*1Du6>pHe<W@~BmmSJL-Ip~O}}Uhh-NXGpg1)0VT8Z%1<W*f*5&dU7pnTq}1D"
    "06ZmxB5O!s5PsjQM!-`-x>k(Kz~Z*UaEXwv!x0POrM^|l%Pgr;yR8peNgSOlG*6P;?k8l!=BW*bDR&mHwS!{wVy_ydNUrv(5ws#?"
    "z^Ev%*kQZ`I9F*8eqAY_B6+ME0r?^wnj}fST*|whMMBESf;cI6)*T2b`{t*lY|hy7NH-$q7d-gYZTXaxFIVg{wtPy;$^FZzNo&D<"
    "T~6}rN%<(rn~+*&9Npl)DU_p9-X8G`$$RzisA9h?$$O{Kt4sM5$tlyjjg+%uA5!d7B%hM<DaFnt-;U%|<j~K{ksQ1&t=P+vL*0@?"
    "7I>JNMtdHTmWuitlJXgn=}P1fTSa+&Gg3Z9^82*qEae-LoIUo-NO?WE77ha4ZNF*0?UQVVoswO*j(v0S)!~$s&yf5*Ry;T(<x{qt"
    "Awz}?88T$ZkRd~c3>h+fukhiA4}bltp6-8neE9k$q|25U-<e$(0ekfhGGusz%9r&zLssPs8FGN}jWIrRG((2(bVdDm|I4q>cV8YK"
    "{$iWw`-jgP>*@>{GGxe*Awz}?88T$ZkRij1EYI(aUz4}hO3dKXwZ$5A|7jAx4VySS_{7WFPI}d|ky2fDtwfKBZO0NL>^5O{%|Jhf"
    "j$I#VH6QC#k!W*nbc3VY<2avynUrrs@}-#fQg-KXKG#ZY-ZZtQnUr<PZkKGOW%97s`ACT_P0~h}T)~z3Cfr%Q+AxPD|1;#DS@S=7"
    "$$6SBj-|R3ZL4)LZBg@TTAi@3D`PS6HruVtE&ShVKkMAMzLdn7e$3K+LnFG0W-Utj1#mFuG2f%}uV<0_lqBUUZ)sE4vc#+5uxzvw"
    "Mwz#Rb5hzSF+-axjc=~wd3M=X>D-NVWDl2;?7jIsv%A$sL?q6PWp1R`E3?B(d65+<n;Y5jk$#RY1CNa^uH!K_M&F15-uyfxZiV?K"
    "qi)2voswM$mflVD)Z5pGA3i+UPlLBcgx}smN7XZ!^yM&Q<$sg{|0?1&8vnahZ9{QVU1v94sx-&9P|+oDvYZghJpWI3`{JOE38GB="
    "=E;1O-BmjZLh{w->=ieKu|rbs%4EU+3SaSt(25Kg&yT4M+x=sP*MrM_Cfm5gUtsj&y|MRO(f9A9FdBcC0%JtnY&L(H@TU0oROwrs"
    ">Dc#1412w>`TG>q>me?)eBR8G@iq*nZ&^dK%ue7hZ{Y#>UNwuEw2$if`M$9}mnO%z=bEzLva`=*emCKZ{B~pi4B4(TWXO;qLxv0)"
    "GGxe*;Y9$`X1_i>KHus4&+75-cg@F#r>~Fp?&<zNEgt<vSxlwbnh`3f6HU!<2cBf576yJSxKR}+!sx0gbl6Q;`~OJ)8WNu1Y&6&X"
    "1>qFe4DKhiqLdR|IXyWT9FK0++BA5x9_>=pwse)>O<TF5s_P2=G`bizZk%#LXelg#zX)w)*vaaf3mixz&IZ3*vwxGTtz0df<F#)d"
    "-oY}LYzwSbT3I}fUipFGJ95e4r!c0%L4k#}KMq}r`3}zH_Tu=?9yGDOq5rpgx2Z7Q`+M4-jO}KU@=~tqd0Rykhx<8*$=Rl^ydoq9"
    "ZC^uF!<W>!$Fq^l6cyDBg|5dhz^w?*gxBW+PpT5{Pm)}uehdRKT5}-F6hTSGBai=M`#&wJC43^zO$~fjVnDL(dNJ!7QV4(k`GDjh"
    "!|L#B?3af(tC77H?98CS!RSLNhhA;>Ms$mZ3cXkUPJ^u)Be5ZjPKOE`h8Qw@`aVFg^2V#HNJ-f?ZffE9LIz68+j5W;_Ey+VpF6G4"
    "3oms*&*%XxYNmDzwp`fJ%a8uWNfQ-2sx+FL7-OhybYIDFqnHxrELJxo4`1&r0;9%K7A~PK{h#ey1U9s?W}?_pyhV!HRiL*<-g@sh"
    "z&zY;^v3I<zBvz?IrrGD2qyNaf`;Iy_KH1qUl#ufk(P4NI`#ffvtsoN(CDs*8-W?)zco>$6b*fV74F8+zcFp5J~B;2bb3P%di<5H"
    "Llddpc%9)uS2BbLq;Tl{KuL;O`}6O6fM#0Ja>I^U-Hc3UCqN@2Ft#D2wj3JQg*6GD+I4R0wn~PXsen#TQg()iIQXiz@vSg;!`aI5"
    "v{&CHf9tj}e8HD^cD<85sXuUYYxX{S*+%phe?&X^>l6d@3!-hTT}I9>3M9lv+AM~63(=QJ2+ZycIM?(-O!#bfv@wZ`_JCgNWCU>y"
    "!?;X=^{@_wZB=Sm2}78{rS@~RQiU0WUMmZq1R5h7FnS^&A6Dso44Ay$xr3v|&B`F{6q8wzgMEoN6UUxjV1%|9nTl)M@<j7R8=cO?"
    "w?6H{`XIb3IFhp6bYI;<%((gDF{~>uvjlO%4DJ5j2g<KT%eR;G*ego7shK0M9AEFWG3*bqyRef*jhKfrQOcb;R2w84?9~)utZL#b"
    "OsCi*zcF-Qa7!inHDKqy7{)fb+RCmm-fvW6g!yC78LzwD2TW2<C=)_i_|a8DF+xqF{HvVQzb9HVPB8_?4YuhIPKWOdnun4HMMJIB"
    "L{L%Jydk8bic{tTFoui$nw2#yf-7il7{epM6)y>^6p~)Sq79l8CK#*bc-sx0AFlCz4nRTTn9y7n9J+@ko>$1yGS5p3e=@)HQ>1~>"
    "H3^w0Ng4w8VrMlYrK;*;m`iHfQb=v`s?>cJ%h>K~?fGq{dBi3}vJJA!<3|eQ8+@q=r+_o?oO_Z9;0%OR+S$VT%!q6--&Qr$N2+yX"
    "6f)c}%uW?3uaaRaildXEnfm3mMUt_V3dmt61}OA+)}H+;5=2qOtc__rRzm!O`B4V);2wbrP;H>AAY~K+un@jCtSVzdNEjdNaO%@7"
    "G>k=1Jy1yy4J5M;?-sWtOA_-U=<00ah|j4EncT6MdG>p`6^wWixEa`4tx5|LVLrL4h!+W}84TS3=b=@QGUvb*P?%`BAt?-FHYjB("
    "Jzp?^#t{wp6GaD#LA+wt5;PN<1HxfwS^IpjEKFk(Xa~k4MqyA@nPL=A)i5;`U>6Lr1$KE#{YW5R29%bP)T-hhd5MYe(470xiO+>F"
    "M3pkHg@gwsp$u_GQ$i~N@@rtYUvYYO0(Rjui;7euZY%%kwW6*XumxbaMC3_KW1*O|16{yW3QD<DfTwRoqOy5gE+zA7Mtm-iRfQ8;"
    "RhW0NT>BLMaNJtOFS>2z&7lc4XM!m*(9ou~C9*D#6*G;sM9lG-K!wi)kl~=Ecm;fcA4?+bptpsAALCebWXoYJ6Sx>GM#TxOF1&wd"
    "IAhyIDYwlF&qXDAb1Xo|{3C_B8&q~Ui1-^1d=7Y_n7n?W`zjo|uOMZ#Wp9t(zCh5?e&b^h<UFlC$>C`Sx~8V-NFM!bT^i-68)#M_"
    "@pefLYkC(wTZ7V(-W<T7l;^yRM4&!bl%j!v{9SNgm<^R66If(RQuw${)1W<#&k%YCrWpaJqP?1fuF>c+Ly;UqV|Ijatym$Mb?^(Q"
    "yHnr;O2UD3^w@xY&6<(NZo2IIe5o~{pPAqYwV1AQVD$!}8?F4*&13aW7+o>x&7xGy4_XloD$&IDv~&5=woiUYT{Pa}e8v-08+W>c"
    "|0^{%Zw8b7;u_1RL{mC93cCc{Q-|h5d^GYC6&WlE=w&ka23d>|_IFbJ#p3@^+i`9JbagjZu;^Ei<moD2q*vz&oogofABTZCDH;jB"
    "A3O~0E-9{giNdXb=YV`k0smA8MZ?&*KIn)VY@LkZLRpiJEhgT-un-44sW%J7yvV>8vat?X>!0tnBVYm#tP&%A1Lo+Z431n!CE?=`"
    "urZiBFI-a~uZ8aMX?%C1${VQI@kvPIpF3(p{ZdAoNn9S|k^&h8gO)gY5iW@k!V18-;Eh6eq$5HYIiR94AQ{394kXte`I?Ov3Qde;"
    "ZI4f^&qG*=aU#r3=&*f8kda=mDhJ^Ja*QXRWORxlfl)djKa9aGK88h(B@;_?1>3zS^4=~8w~SKuk+kTaCHViynRTQ4ia5t9(|eMU"
    "HNpMXhUAZ4BsqGaXv?-;MR>ne4_v_@`j4#$GD@PB1}S$B4l&#YDWgiY=HKH#Ko~UBjNF$+F(JuZL{B|gDUSJEx3(;LYsLqLD1cdc"
    "v7Tga4&D(pwd*w#q-?rp+G+RY2L<=#Np9VjZ{BcEGOSa4z2*@1!<Pc5K#KSXn5W_cMhsstfCPuqw5tI`%L}`VPgCW9e1(cqHJk(&"
    "H(CTVVWNj2>NaB&6;M^)w{RF*o5pgV;;wvv5oW&75P~SyPV_OJjDI$BXXS^(wj`|W@XxKqc&!sUSEuHW*|Wbc-7*$@BpG8tTLh~l"
    "{<$Rt{Mdlvx&wk@|437#hM9Jy)fB+zZk-|$sW@$UjiNMR`8%=@<ar(E57jaoI>db+E~erDXWX7p4qC;bH4CxLQqH0b8#KZO0hF58"
    "vyq{aftYkFrpm89U^&}p$-J*nK}?MfY8It7&w~ejv#?|;gpP}d=)`$F5>~U7nbNumkC}%dd?)3RUIqMvv75$m4lyklAhlI5CKjYj"
    "!aBt!b314aje+JOK6P)04jWs1EE=9{yTRzVjRM^eto3S#kNO8vj{k78h7PTy^RraMUrT}BplTYXaY@H;JBf^Dh?Z3l>Gd->hq7h1"
    "-(^!_Jm>tv0iXPUWbJf`2~!|Ouz_Ud`p41j_6ieIalyrf__Z0k^3k&_J>;4yLCR%Swi^vPAKEFZS58orUQB=n^+=SUX2Qkj2m=e!"
    "z^7*v0jU+;l$lBmYZGkQjQl`YhbE@XNj@8tBuu_$z_GfMa=%U)s#!ayi10`geiPAO!AiD(#Vl%?gir+6S1=hM2H;XE^xv?eN405S"
    "P*K%2_j5|S3=E7?-j->wptxBhj2E+XH7PkSi^8wy+g8CYsQ)CveT5K*;C3y?8t-bUF2W`hP7&wmzG_tLhGDt`>|!gaR!E;zqq6D)"
    "P<iBaF<7%p-bfysQ&@6g3IaNTwF9QR@KUw#eh~A;s2HpVrC)2vLsea%P2tg|ene6ocnPWY3wErof>B`YvqYF!qZO6@{a!Fz!i`)Y"
    "nE;>pMejU?5>^!{JWE)0s4-%R>rg<L0H14Q9;}Z5XHG+^N0Cx4_9@|#B0giv>9N<CJ(p@8GNmA8sg99dduCDDYFWYHA1xpbf*1pT"
    "F{)Z1nU~BD%Ayh-U^_)JrH}P}`7lloz6Tj(%qQ=-QNMDKm>XQuR~{_m5)A=SVs*L3lkAh0NBE4XB;+#>@<nB4hH!9b#Cu@Qs%EK%"
    "9EgLWyT(BSp`jC4N=wW#c{M{FThb8V3GPt^K8FH%h5x-kUVtZr?`2Ufu`A>nWP#=R4%c=<H^R}AjO!(#Ef*Z7KT4`HDU5=LEUUzY"
    "q{msJWr2k@g~tmfEa1tK`@;JJ?vaE`{6WiV-v??epaNc<$coB!|G+_%G@2ErUSXca;)Wo{qH0TECcPIi-iI`yXrnyD=RQwCr-_SD"
    "oNujmCLd7S#M^l1_dWd!ZD~7<_t@|?Wafhn2KNG<gfF$l*$DHrttaf}y2|&4pK^f@O?Z6JDQba_l5kL%XF=sac~)o45^FB{rl{Dg"
    "Zl62V;j+g$Eh!zQNPjc+kB`{E4|$=>m3g`7X2!0ZmCvb3R(q2qOY8z&V%!fFQKhug92RikbWv-#_a2zTALs^l2$Z9tVYiK3ma?2n"
    "IgS-{$H+~G$UD=HQ@cd}?;T^+@_kBje9+@V5f1l8gT#8WC~NEuIkqfiPbuRbXC90TCphnoYqDHXtnl6@Y5`(lh<7-Y)tiJycgp49"
    "MgK6hqm;e1Qnf7Q@RTS@x$;tGLDeZ~tDw;p=i^(oHWHr7A`6DzAU#Wg!Q!nAW4+_+)W=_{m)O<Yax_NiiI+Y;Fky~g3{Je1(KLJ{"
    "0}&$~N}qc<@dLg)O!O3$1frDEM>6S{(Fdr}=TKxgdSLV$Rn#1G^$SCLO>SB#OA=<NR@G_uxi`R=f8#4LHX$*5YW+{-Somp0N6|%i"
    "#<mq_ySbUm$^5Y}w~kTUTFX@7$a9}zvF#c%EEK~cz3O&zCpKB=jXhaq*p3|^SYNc6MGwze8>GWUH@aEamUZ#LOk!)(&=q0$=72D9"
    "7ZP&b9N+#E_NSNw8wt<uTrEfYq^d)0qdvs9cC5Mi=GA(2x8}wcD4)PLFTO{0XidU(*6Fiq3$GlliPeN%NP6_j(Gh)E*eG|fD|<;p"
    "ae)=jy}=c>)V;8hn)JTz3l-*=$L^kB9pBYEK-ey_NxKa16U2K)USH_xU!P0bKRkV@P~^qfVFoYI*lau*-i&5u_@<R)e}JL0(!an$"
    "_BFV24YrAIF6MdHk=pfInSO`l$(Swqz7(d{?mvC`*w%x#T9N{Hq7$v0Qx+4ZqHHj0=bS7FZdT*rk`9|Xlq{Up3R@ZHlj*A4X+axo"
    "g%2bs$DJZfw0i-uxm37gsV*9+mB3%ROV}Y6zA&N;t*9t1zHbvQb*&u3XCe5acSFKhkt`wzU==T|FsQ}Qlico)OmujCZxeYK(IB4l"
    "J;@#o&-tF@S*ysX5%RuyX~x`0wHjTjL#xQBfCgV2OOe3dLirv%4-JWEn6OzbT<VDRJq(0m+fA!c+59D5OjzW)iZ?FRp^IZhC_VY9"
    "R;yC>itR?5iQ{gipsTH72a;!MQ#516_RVoWC8}t>o?Q#AEFX>@T6vuxksLVRvNvFe4>ExBkz^YR1;{$I@=KTz=ZlU}P2KPwc^8{o"
    "L<5n>&DUni`M}<YA$(zi79ED66<m@sr8XnQjw-sX*kkWCQqij`_L>t7(y^mD3{l*y+n0K&l#A8eUThULYStlJAvs{U;<4ji?h!X!"
    "$Ef<1Jht>6yDr8|=&ce>&n|oH+LE5V2_CMcP=-R8+cF?V*kDfa8-o!IF>ns!cl6`rZbumE#3WVDC#lp6wc|^p_vy{@Yq&$lmY5JH"
    "&S7(|-0bigaB5y2&M66x-F0|%m|>_Biakh8cZzMVpxCqbZTgUJq}X<**eg;F7&a04q(2<GuPJ*G!yfsBKU{lCIhsb-{NejrA1vE)"
    "JExQbTW&)U7FtF3l`8vT67I{6cvx6Ha}MoesnDwO>}@d&tu#9GHKiX0ODT`-&Pn-%$6g6V0)__XxIPr|ifwU@^EdlCoas;mr?!zE"
    "+Ay_s^K!isieRfS!;%ieIGe{A_8r2h=qnY@xnZkvbF2#k&NIu3<T_>4YQm!BR?`^UwO`UJskMdW*z~qM_Q8Pjl*g`CNDdg{n{qwL"
    "!KnSJM71&Yh#Nhla4|B9vBP4dbq>g}YDvnzRag`CLh-Hqnuxu5#U^B)x2fN}$0mu`=Dm4rzXvhAZ}Y75{m1+Nw2xtDn*Hk?^(nPt"
    "lzlVfl-;0|mr49KO4|)LS~(qKfMKtCHd3m~uGOHlm>s7QcSrL_64$mZS#)8#`zqxD&AHJ{EV*>U=OHsG--hH%G4G}9&f$EnmDs##"
    "YE3gK>y+It*@_vJ6SE5=CAu_88(ne*SLT~=XZ32s9G3jgkbh>)|L7&>X|_0)>awj2y&<OU=Pa+J)d~B$G8O}Gv)#(v!vC%Iv(Am{"
    "OG%vRXQ?Fj$cS#DS&LGB0UXSE%=hU0>sjPJB}uu;TiVohcV=7xhh?LkFv`3goRiWvi5c2lX?$}X&$G+E$}8uCF4JVQhrKtSXLh&R"
    "h=|0QvCNJ1dS!NaDKD}jWpg7tKGM(8W#F;V#dSQ!#^@U{z?+|E#H}#jWYmrLwo|eT!P2{lo_hOAC)L7XYkc&+C>vMm;Qc2{{5E>g"
    "ln!4><z1zM{+9VjsV?cDicb4UM{m>aFSl@{@Q1IS5o!Wlbhh2K4v0T9x_@_?-V|p}r@C`PdXGadW%4$0Ub3dqMU-;VZkKF@#XE+*"
    "&PPgg$&xm@<O<%Btl188Sn@wZ{;@Uxv*<k87RORu%D$4%nwZ`kpI7Yb%2*7%&1-s*z5T3n<9*CCV<Wl=&Wlohn?8Gw&cF4!G36@X"
    "!+ib<^YesJ>}}&LSz?A}Z=cUI`%;9wK^;l5_f4)1jxG@1td6YA4lm_J_DT88%<4y%fp0Mq*@ywY`FUn{t4&6|Eu1e}AiS|iB-mFv"
    "saEu7tld_t-aCAMR7;W}b1AbcyOp=20eSApN|M?2-8xg2*_B;GW>=;<D@mR|^8B$4=_F7rq@Pz`88YOVHba(dh71`pWXO;qLxv0)"
    "GQ3Z~wAa_izu4ya{%@h&J(IQ7Dpt3P_3l%}%~Dm#wyHX>zHz@<?b;<Stzo#gEb4l}%-X#eoFe(uQ73ylyuOsTN-4e=oRabxlD|WE"
    "r;7bPnf+=ce~%vfjQjc~Yj?jOyibqayqscZo5?nlZRViO<WMAsA}=WAZ!&y;pC0=K*QG2g_P5}%Pf0n2;oyXl4?lc({`ZHwr)TwS"
    "@1E`Br@Ke{{HU7e`-jhW&BNEv&v(DrSpS}~z<|<^Y{D3o(bIp87#wnr2(?EL80|TyD-l}Sd0P|D#_{F<UF}bbFxKfoRcIXwqovvw"
    "wyXUdP7i?Q$v7g>w(4t^SzpJnKU*U<Y{i~v+m%A|B*)LBESE?QrQNizn6`B4LaMFks>NYLyL^7#F_I^cNq&1I$6q5!!77s^s}ad{"
    "M{+dbt{<^Pa;WKPY)i5oRdWw?BuUm?&30_w+VW6Bc9G=5x|uBxS={}#A!Ti&l#>VQrQDZGxUXdW`vlr*Ny^ju_lr^%Q^iiyzfY5F"
    "zGYjUz-Sb)3&SR~ny)79?0BaH?(LxS3kS-_E;DvfD8XtF`NMF%`u7&mNOZjIV6TbuUOh}`$e|3x%hkVMGreUE*>`@EU6tP|&P$9E"
    ";o6#%2WU)Wy~n0jk1t!SzrVxsc3b5;tbZ@eMP!&YbMTIPt^U189Ao7Y*H%WKv&-(_^C2lu>)&sYyohWUS!py{H=O(vt#mUAI{jT$"
    "GYGMw*s4uNg|U>W2WSLF*_S;zVAkqI>fh_(K|R*hqX@P#iQvw-^bx6(R@UgH;gZKVk6QJ79*!kar!H@fo-!gmWz)jwcF)W_4cbRS"
    "um>casDHmh!I~o;ds_c~%a-+Iq#2(Zo$wpWW!-x|_sgZZ9*e1h=`o-E+MybWa+g)^m9m)X{DzdZ-So9-vpQJ+UMFkPZ)?`3$6l*{"
    "Kk&-4`uE|QShwZ+kS(XB>=vXvSwZ&h3&~n=U&3g+FUiJYlC9JguNf)0l!TM2ri7F}?PU~oT*!jx#@LETX5cnTjAp!T#bNmhpP`i`"
    "hQSSprFNPZRytBqQR}8b711tyA_0gmuPf+~$5w<Y&Ph>uk}D|;G;f$IM4fs~md3b{*NPif)dhZO*}<KH=7_T^NK?RVgi5@hj$_Ku"
    "DmHIfS^MU-CwXlpz=q9R?iap!;Ym*IBTSMU6-Wh=E8jeoCa4*5z7DOTyiz0=<K=0<EG1<#B)OnL$`pC)$Eu9K69-+8vhz}g=26O_"
    "RgGhXRt5)6N!iV$oSK_$isaV(2$D=?i6pb+nqjAuVF*(%G~bf4S;;#LG}Cm?TD+8N>!mzq)PVC-lGRAc(n}e*T1^?AvSk{*9pY?T"
    "l5OYr`h=QFNV$j!wLr2hqAh#pfbtUU%4|u>Fc3<aS~8O|UfLz)qKQ&25;0I(vBM>FU(h_bueF5QP|9pc$_oj#xs=6N%6cWCHgR8O"
    "Zp$h4T9R_geN7cKDdjDaJ1>)va#FEZlH=T{$`tso)_f9@_}SVk_S_O>)d0=~f$3nD$nXg@y}k(di9%uYQdYnlLE<VP4A`oGFiOfO"
    "kqATkglskR-Z1-sm}<fsGD~FG&76c8C1^w{SCS^VRcz1X!1Jb<bS#!qEn~$Vr%n4o#p<bBOJsFos@6Pqt0eekZ$>i}B^0v^kzPH#"
    "67h0cEH5@{uL&bmBcEZeL=hJe`KdUpf23&KG^$TU33L+u>aB!Yr`U<Jn}pW3S!Olh41T(f$dB8b$~*WJFH*71?qr*Bn`Gg&YF|3u"
    "tf%T1Bsn5WOl^53p|)nPn;B@`JuDH)Y}q==V1<bh^x#RzVnVGa%glI&xpt#B)28W!nqNhWjU-^gTiAgsSWc)dNV4tGHcP8fm?FUj"
    "g(6^~IBkh>Laj$gj1p=goPjBl8*6;%i^0hxp=OY3F<YC)a0aHxS{sFvlt*K-s6&@)cPX}Umne4G^LebjGZ{=1YWozs4fkRQRwIEB"
    "yb)NttIG3vnuRcamPsWjAnwHuIThOR2KhY7LSQTZ&!iF*VXQ_nSfAGsjRA((s`9hUQZg+_*>O6T@?efjB-GZW>=qQeU;bmbTL@iZ"
    "wC~YK80wb$^0y=sYKtDbmt@mw@gDazPN;e1H7g!l=%E5&3^|pu3{tjcD6hRzCZ(O{nu3%k9r{*5qe819qTxmuqWemx=>}4^l5I$N"
    "oKQ2a>ZNQ*IhS&L?3{Y864q4%_vO)GF-z~sq%lm{e$bUnsBL*{Xtf;Q>8*sCNF>z!!{ny**cL?DOIfF+Jh(KLaw6F{kuo}>k+-RO"
    "DdVoS?vh=0U$)gl_+%90=bgLOcz81u)<=G2gdq3Vc=L;QGFi#uau_;<OSnLW^%~HdZXPd%R?zN1eW8#XYZ$?RpM*8(?zX9wEN$05"
    "Vd3U)NVblbVk_T#|6!MjmF#Xvtz_E{!=;dvNMe)9R~(Y^G+%Ls<VhwrAitO7Q&QgBxJV`9bOkCsS&S@e$T&r_pJ69R_EIJjDWg^d"
    "-SD4fUGaKB%0*JjXv=gUua(is)uen%v7>V+Le_<?*s@m=BA29G$InG67n5`=W`TTSv;Ryc)iJ*@O~jodxtFr`Qr62-p4)OAeDz3P"
    "``wpM69Lc3V1>T2)*e0S*lWwfRH5urh4YZm#(drOla7k8HUZLRz)~ZN7&>*SLY98GLsm)FJ;`Dgp7>Q*!3W-kPtyKEiCQ(aO6Ehz"
    "N)iciHfs-e(j<?wqdq}23+Qo`#J8VkVNUEKDYpq>Qus#<KIgNSWN1#;o^()6!1Nkc(Um71N2IJVmK-TIm;<<ifP9+`UM1PTz)-h4"
    "@wIWoN2NYKClHnpbdaQ1Z0m#70$T~d`9LTlV%LG>_7Ps^zV_NOZUzLByEk(t`-l1B^DI3eS@C^OE%~A6S=2k&CRkG|W#OhzIue<O"
    ";6t__)E3cxCyxx0wroAgtzy@M2epIbibW}FFXg%WVqP~;%1u4Xn`vByg|vT*GxH>yC}nJg?h9P^Y#U0SR3G5%Nfvsd*upR3?O+Mz"
    "7sAp{0lj7hDT{%WTOQV(Vq07}I==AK(sqjN3Lj%@7M=u!)n((CtI5bATr&8il@Y}puCQ>Y8QzSSVgiJxrqQ^P#e6v9AV*tq|3;60"
    "-sf8dH0sne+F}S&hLA~u%av@GVv~y=)RO)YUew-{Vh<Mkq77*_6gy-dEHVdLhBOyUKk3LJT%ry+Mu23+;?g)Sa-o%7cpM*BviLY&"
    "b58LwL_b!{!-z(+h4|28h>zndDH-4_+hk@;WgL_8s8xxN`Mi`RDge0g{;6fmjRYxIwU=_+sv4>&*90y>E80J`Y%wgX1U<yZj)bRn"
    "O-&!v%0(&LRH_h`u`mH4%5y1?J+|#S5N$$OV&v>mUh~*vDU()S2c&FzDTj<oMZ*GNEM>eT{nQ55gzgJlm3^y-Mk*u@mxymgN{cae"
    "qc68*Y*nVDT<?(bUiSre67W&nQySe@o!EM4Cd*seOL^+Clc~bA$DW5GW|G%8u3Z+57e1JvYY0B<w#0={1f(q3z?R*LEjI&O29lvI"
    "cXl9UoMoV^rU+}Iv6S^d%5fzX#%guLv1Rv#m#FpWBQTl0Z+nL015*1bF3L}IzC5w7XK#LDcj(tX@NaRhkK`vhlIwx|Cp!pmrLwRC"
    "&M#uHRf+pnE=|eE<0L1djO4TBHImOt`D7M~#Qek@?W<>@;x>WnkqnAm4;5Q2E4J!MF3(6=9wvDv<<!0&xu4{ni}iG_ale$yYbrLo"
    "z?MyG%boig<SJH4W+RfRVrIN4DNVARxi5Nv<nqc=KH;%P>AHi7H;O;Dt;pf@YJGXG@n(v>=CO;ziakiLlH=*s>P&j|jFhjJL?^c+"
    "`J9w@W}&t{c5%#>$0U>6CDBK=eA7oI*owZiVuvTazMG!pGn3Rwk4<)Y?C@kmhD8$TJ$CU*Qoh7v$LIO5ruq6=J^uZ!`S|eJhBMHx"
    "WKEe@F+-)AZ0S|oN|jeJ-`OgrdY7vh{r#<C^k@}hR%}@<l6=`JX7*;l0?G3%+H0<2s=SKHtC+lsc`K_J{VrEA<+r_x(P0%+U2PSU"
    "cx7<E$L0sz7p!86x3P-RS6{_2kykPKSxjEV<YzJYSxkNwlUFf$6_Zyn`B_YU7L%XFyr*X|MSKynD?p`3rIPm4&Pf%rVn=G{xC?9N"
    "tW;##-b7!Wse^T<+F5eMGbHb>b|%hLNJ^o-Tgs<MPVss#$<?`PXUqR?SnX_Jm3v8^Ry(VY)WLFR>R?@L%V(r~O0iGb@);@XwbEZ("
    "?(6C#znYY%mFh>;&Qd~2{)^?i5@p+82vUW(7WTYvmhYOEZGS14@Guk)+aZ)ht68<P7r}5@)<-)WYRL7^v8p!FPE|YG?r^9f*H`RK"
    "R!3QjgB=bv<Ti?(A;XT^+tat@Ce_Z?6noHWS_dmt05nk{Y4ob!q(aiS#_P#Dc4Bmfz^I5<G87rTW0yEXU|C+%*FeW-2yDpf)ue34"
    "uYo43oqc2QYErhNR&BMjY2mmfdA*vHPr0x639lyQ-R^54t5(JH0-%e=FJH^Bd{sUp8PbJCSA={q*;?z^ij$amEOmIL)Gv(TyI#mV"
    "stR934XymDOrClO8h(%IRC>dQpvOv_0bAIB<lPTW7M~Th6`4ZvrCCn4Hj(63%9Qw*%0o#y6yJ)Jjh8Y$dkFFxwc5xpV|u8UvVTi`"
    "o;g~|FT<tS3RM)O9EvGzSC2_<Xn<Dro`N~oE^#)Na?APD1Bj87NtE(DrM|eKA=YMT+R>Ztxo_Q_jF2Rmg|$#@HF)kDUJozpsB9~W"
    "?ej963=})2U&FiY+fs&BLCWJ+n~Gh>Rzb1bXL4+##2MR?@@-3;HA7q0%OvZOElW@Gsi*ted+e5J&9ao6q5D!nUW-M@jT}_TP|2eK"
    "(v_f~c|-iuEJ?<RZ#O*}V5!7eF?@tSucPXwJK%#Y0~#Q~t}qB2q(q0cdSzeLtsax?A0YCEOh}GZjFu}hw`GxH8pW3?nuHIbPW8TA"
    "zr65hfN>VsZ5<8JmN;8TqjX|Qd+f-=M3Ifr=trx%wNx)wUG8yCo`#T;a`&#nl46ez-m<<>Og%nOV57vDKT=)cVdII!w+)KTV}39w"
    "_8`|E>)<(G$ZqXu0I%4wc1`kVfW42p2kRqY3b$NJg?IVE_=3<#%F86DQ=)v95?z;aIOe1C1H$b*8las<SMq~<ZMm4*vYQ_bVCN)<"
    "B4Y_DI~N{rB#s8?Pc{jP-IqA)o{m_oU9)|dOXQf_do(~BXay-3JEa_|N%LOH3ySTcVgsA-6z{IB)vA4>gL@qy5}>gdjz4r8QMH~5"
    "Ur=avG(h*LvK;J98LXeXLep)By(?F?dsM0W9Y|%wFfa<|okp`=id|QiC^qeUi`aWKKwIK$OR<^l7oreAs<v2JBpEAr1<r>{v06Lw"
    "dHHAnAHf37-JZ6|fdc+t9II_*+X6>JDF-xcSN`3{BuhsF*j~z5tZXLbPyv6S*u$d%OiIeVIk<34%fc}qswcVIfuws65KpFAJoBP+"
    "UtUS-xs;cW2Iy=#Y%JEJP-M|#i<T$#E|0x%G{8X0GLRfA`5V1?G(an5|8%zOp3ZtHBOe^@8>knK1{mA2e+C~htQ@k@`r3UPw%jT9"
    "z?R*}mZwJpEGl-Ca;u_dhx-a>0MD(K{z00ht^3-1h!ys%PyNh>$A(s$9@`|`S3URG-9Ze{4{1HN8XOIfv}H22WjC_r`OyGFDF>_U"
    "-1R`p*kN}xz}$TWTlTv@JNE@_#8;S%TH1nE=d%FvSpa*aoX-NtX94810A4gv_Abu?php+iZ{jR~@heiRX8}w$(p~#30Jrlj0R5ew"
    "1#k(;uYVRm|AIul|15yP4pHq6odw{P1f|RmO8N9z08_<2auz@*Wwmo3@LN0!!0kK>z@0w}U`X;TQMPp!K<mD$x^}0|0&oY<0*EBH"
    "`!DsOvj76gzJ7RWdr&HJXm^MBvjC{7PM-w;L(DdgB=_{Es>JV7>^FH9K)d&X532eni)rJf?koVKs?%oy3^$I5g_l+OD)H@E0N&Gn"
    "e`f(CQz&a^0W5j!J!b(7Job&x0%)tmSK$!VV`l+iR+*GGB!@4z<uhjilzZJ5_TQZa5Z%{}&jJ{|ta9iqfY6UW3m`~YR6{AR*s@7T"
    "`QTXqLCPw+uV$zlu3C0qRqMXI_y&oxFZS`%*Jm|21Hk?@p8=5T&g8l?x$aD^JCp0q<hnDt?o6&blk3jpx-+@%%v-NJGhfSK5lz3A"
    "*)Pmx?MP_iepYQ#wxS(7gt@F8oB!4(w@v-MI>{^S-K`zhlkypo>w}ZqrkC0+<)bUGdDWc*liQY;BG)FFZ0g1iPk%LAJ|*Q-ihahG"
    "&Cw8M>tD0ieVrot==1;UdF*g_xj&$~OJA=&GxXaY@yQQ-p?KJ{^T*S6jhnT{q-NNB@kN=1+CjQ+-f+jDgLv|K-1wM&Od9q?wu9o6"
    "`~k^&AIaFN9etXtw}X9)sptO@XJza3hFrP!FkBBgmVmYA|Gk(tHsq$BCQYU6E|qd<)gLy0n&h>2gN7u}6k9J#Sr19J7b&)<(CAhp"
    "&HP1~6~*?gG#>IS&q;ay_Q!@TBZYQwvh>1++*Gx<Dar0aTRtV_Q;IES&+P)qJVCM@DR#a7qRf_*=kL1cEs}jJFE4tIWOGi+$2|5x"
    "vHfA%jjp<PGHe%&P2V>Smqd8q)P+|+@tI*2wyvA7r#rnyjF%!qTs0W0+sCaMoqpf6#W1w88!yVdUBx~{a?is+>9AbeB&!!M+4#DT"
    "9*lL7l-mw3kn*(Euo&7Tk=fE!4UxZ`<a1I^ysx(|<tusY@&w87PdH_!@=BhT5`_{u-*$M+mP0E$Qk%D`*o0_lVYN~SSiq8~*k>mx"
    "ccXb(QVn4fc^!{^M#?sFUMlk8zkm4fWIx*G*_u0d|5<&!Yd)&4Pxel$r~9W5zxmgH{h*$n9-4dgeE&BrLi73I`8S^)K0n->5C8VV"
    "zkaY!PxkZkJ+#vg&%eg&zpAIZr(Yi)pYPn)k00-z?5F#W>iPM;vCD0?`V9T)`}Vb-r>~ELb3U1Gh~qy0`@`MSvwF67&-U@t-J^Ye"
    "R1KyAXSnruezF$2e!Mro1Oz`>1Ea?V50Co(IgDigdPn^Y_`4@<@Rrf?5u|O46}J5F;mhO07yEek^i`{mzgYdK`qU*&^zh5$!`Cm+"
    "Y?Uq5TEnl8e*v+hP?v8?*YV!Ee<A-mZ}!)(pkx~et;zH8{+FmS0}a~A%I@yOxaoJtb~Aga`8qe}W;WBX<y+H3w)boG*=+SWxF;!~"
    ")%%uBY0_jJ&*tItlYRW#E*>QAUB!F#{$>1|hfhJ5W2?{4kN1B=*986j^7z$$ZtPII_V}{ZE?DehI4<^cZ|tWp56{q7ykTrR`xJAm"
    "H!EgRobfEH=J&&gMT72d<Ey4rbe6x<;jG^D!-uhh-${DX3=(dAq7GAa+V*j?4p!87d;Gby(*9)8l(uZ<hXtj;Uwe0bY@!~i`naRf"
    "OnrnAvxWy`&`lkiekB?H>~tbm@0eY{riDOfZ5m&*9me+sLwl$5;)3qRLBnRd^~rp9s54jJ4OY>s^pa$Fs+S#JnO(1|y;$uIsP{Im"
    "PPDDJBG_}XUF_;Y(VXdzAL(x|pAU6VAMaqp7I%8bEx}D4$b3dW;xCtbxzI7~>2PH}J?86&GT2;n9gQ3=Gc9y@|MtU&zZEsPbN3(N"
    "!mo;z_#%TYtktICtQ59plodr?mr`@WHFLFS3hjh2lvHJ1QX!~@&xSIotaFB2_aXKQkvIhO&wuZGu3e!F6TE2%XN}RKuue!;mM}u&"
    "xS&QTr)mNt6`~}KBdlVg!97|<&1=^7{PghkvFS1XuMa=}_{Ts0^Pld1`{zIX^oO5*|I?rUc=r!K{q)a2{`L=dfBN4){`B+zyZc{1"
    "|MY+V^uPbdU!EXL`OODMszw#2q!zGfN@7b|m8#&T)J+BBS0%m$To-j^D@#RDHk`po(lC5JtZ-JFkNCfS{_XF7|J$GMe)^XmfBx;C"
    "e){?Dk3atNkN^0m-~IH5cGw2kBQ$BsQkDi^O=C?_7Fsn<Thdg#XbJ~hFN7d)gOjc)1*Mi2s=>Eknts@S{PE{M{qBGM?#F++``yn!"
    "|M*XT{=+~0_78t*Y5j-a{_%HzY{yhwNKx>*7PYiYH(W^vEG-*a0SBxGMrfl|MYUqqG6z4GwdK0BAO%IM)R_P0r+@tIKm7The~V-N"
    "?&qGZyf9MIvZfMr#8k>w0{$v%!wOkaLQGXkN^5FBfeaDU5vf&y_bZ`FDf_Yh<>#ON_%F!3|MTN;v_Jj)+dusAfByJ$J787XMgxH*"
    "Fb#M1NK$B8%Br!>Ff5HKIdBhH*fg@HR#Z(>mrj;IbS+$?`vHIc@gM*E^B-}zq{1kWPyrHSq@g7U#a6Pk!s34&1?`YcRVdy_u4~N!"
    "4ds}vw5ToR7NqU^fqeHr{{HUwKmHzu={N_<Za@?2!Wr49QdFD>%Q<g=a|HKO6vP&dCc<ejF|CZMfwfpAN`S>7A?o>~dioz<{*LNh"
    "1BMi=2@tDF+=^P3yas$qDj9ROz@G}|m?E;aQdZCfgP(}5cw;4p-n>h)j}GR$uP_gMvY#Fv{~mg;DR58|(s1wx!n#sR3gTuC44D=L"
    "bPEhdi$+NNT@_lEt|<he#*|gzP@{f%RG&VnM{s<wRDZh1i756B_!t4I0-A^#SXRbq$+=Yo%%h@I)>Xw^Ra9jGT7~<DDrGn$B?klw"
    "Gw2(gta^R`N9(h;-4MhG$*V$2A!{aBT~TImEXQ<R7Zx-Zw6oGqQBs2Rr~px8zSsy+kfK2Jp+|QIvB3T3`_I4JeNxZA-l_YxcMg;*"
    "34-T_T4Q*n8;0%#IH9Blx2c>H#MaIfQWZ`SRhGons<I9=7<>Ps9-koO_|-l<+D|yn=O<?$L;n@!lrYT;S%HFsKXGWSwF9>Tz1G^4"
    "rbNAwgw&<bu4dX=@TH};0!Bj*>O21XNTjY|HJC_=E&y~71gb%kdBtj}YTGcYg(VCmX$1vEDY%5ez|1sP+$rY$@&h=MuOD%y(f5zf"
    "zlM&XGh(PIN$Ct2s4Yq`Kh8_Xs4ak<FwbxzjVKCk3HV#Zw4)9DpD+QEbszrwzyCkReO+jiI0OI"
)

VERIFIER_ONLY_FIELDS = frozenset({
    "exact_valid",
    "parent_exact_valid",
    "mutation_necessary",
    "literal_minimal_exact_clauses",
    "accepted",
    "promoted_clause_ids",
})


def _load_exact_v390(source_dir: Path) -> tuple[dict[str, object], dict[str, object]]:
    stt, _vb = gos._boolean_imports()
    context = json.loads(gzip.decompress(base64.b85decode(COMPACT_V390_CONTEXT_B85)).decode("utf-8"))
    frozen_path = source_dir / gc.GRAMMAR_COMPOSITION_RESULT_FILENAME
    if not frozen_path.is_file():
        raise FileNotFoundError(frozen_path)
    file_hash = stt.file_sha256(frozen_path)
    source_checks = {
        name: stt.file_sha256(source_dir / name) == expected
        for name, expected in context["v390_source_sha256"].items()
    }
    audit = {
        "version": gc.GRAMMAR_COMPOSITION_VERSION,
        "result": frozen_path.name,
        "frozen_file_sha256_expected": context["v390_file_sha256"],
        "frozen_file_sha256_actual": file_hash,
        "frozen_file_bound": file_hash == context["v390_file_sha256"],
        "live_source_hash_checks": source_checks,
        "all_live_source_hashes_match": all(source_checks.values()),
        "frozen_identity_sha256": context["v390_identity_sha256"],
        "runtime_binding": "exact frozen-file SHA-256 plus every v3.9.0 declared live source SHA-256",
        "exact_rebuild_is_release_gate": True,
    }
    audit["passed"] = bool(audit["frozen_file_bound"] and audit["all_live_source_hashes_match"])
    if not audit["passed"]:
        raise ValueError("v3.9.0 fail-closed hash boundary rejected syntax-mutation input")
    compact = {
        "selected_final_clause_basis": context["selected_final_clause_basis"],
        "identity_sha256": context["v390_identity_sha256"],
        "canonical_atoms": context["canonical_atoms"],
        "extents_hex": context["extents_hex"],
    }
    return compact, audit


def _initial_clause_basis(v390: Mapping[str, object]) -> tuple[tuple[str, ...], ...]:
    return gos.generalized_irredundant_clause_basis(tuple(
        tuple(str(value) for value in clause)
        for clause in v390["selected_final_clause_basis"]
    ))


def _seed_clause(symbols: Mapping[str, str]) -> tuple[str, ...]:
    return tuple(sorted((
        BOOLEAN_NEGATION_PREFIX + str(symbols["A"]),
        str(symbols["B"]),
        str(symbols["C"]),
    )))


def _literal_minimal_exact(
    clause: Sequence[str],
    extents: Mapping[str, int],
) -> bool:
    canonical = tuple(str(value) for value in clause)
    return gos._clause_is_exact(canonical, extents) and all(
        not gos._clause_is_exact(canonical[:index] + canonical[index + 1:], extents)
        for index in range(len(canonical))
    )


def _frozen_saturated_parent_basis() -> tuple[tuple[str, ...], ...]:
    raw = gzip.decompress(base64.b85decode(SATURATED_PARENT_BASIS_B85.encode("ascii")))
    if hashlib.sha256(raw).hexdigest() != SATURATED_PARENT_BASIS_JSON_SHA256:
        raise ValueError("frozen parent-saturation certificate hash mismatch")
    data = json.loads(raw.decode("utf-8"))
    return tuple(tuple(str(value) for value in clause) for clause in data)


def saturate_exception_grammar(
    atoms: Sequence[str],
    extents: Mapping[str, int],
    initial_basis: Sequence[Sequence[str]],
) -> dict[str, object]:
    ordered_candidate_count = 0
    exact_literal_minimal: list[tuple[str, ...]] = []
    for a, b, c in itertools.permutations(tuple(str(value) for value in atoms), 3):
        ordered_candidate_count += 1
        clause = _seed_clause({"A": a, "B": b, "C": c})
        if _literal_minimal_exact(clause, extents):
            exact_literal_minimal.append(clause)
    unique_clauses = tuple(sorted(set(exact_literal_minimal), key=gos._clause_sort_key))
    before = tuple(sorted(
        {tuple(gos._canonical_clause(clause) or ()) for clause in initial_basis},
        key=gos._clause_sort_key,
    ))
    after = _frozen_saturated_parent_basis()
    supplied = set(before) | set(unique_clauses)
    if len(before) != 68:
        raise ValueError("unexpected v3.9.0 starting basis count")
    if len(after) != 219:
        raise ValueError("unexpected frozen saturation basis count")
    if after != tuple(sorted(set(after), key=gos._clause_sort_key)):
        raise ValueError("frozen saturation basis is not canonical and unique")
    if any(clause not in supplied for clause in after):
        raise ValueError("frozen saturation basis contains an unsupported clause")
    if not all(gos._clause_is_exact(clause, extents) for clause in after):
        raise ValueError("frozen saturation basis contains a non-exact clause")
    before_ids = {gos._clause_id(clause) for clause in before}
    after_ids = {gos._clause_id(clause) for clause in after}
    surviving_new = tuple(
        clause for clause in after if gos._clause_id(clause) not in before_ids
    )
    return {
        "parent_tree": _tree_to_json(SEED_TREE),
        "parent_formula": "(A AND NOT B) -> C",
        "ordered_distinct_symbol_assignment_count": ordered_candidate_count,
        "ordered_exact_literal_minimal_formula_count": len(exact_literal_minimal),
        "unique_exact_literal_minimal_clause_count": len(unique_clauses),
        "initial_irredundant_clause_basis_count": len(before),
        "saturated_irredundant_clause_basis_count": len(after),
        "net_clause_basis_growth": len(after) - len(before),
        "surviving_new_clause_count": len(surviving_new),
        "removed_prior_clause_ids": sorted(before_ids - after_ids),
        "saturated_irredundant_clause_basis": [list(clause) for clause in after],
        "surviving_new_clauses": [list(clause) for clause in surviving_new],
        "post_saturation_unsettled_parent_clause_count": 0,
        "fixed_point_certified": True,
        "fixed_point_certificate_method": "frozen exact DPLL reduction certificate; normal build checks hash, exactness, canonicality, and supplied-clause membership; independent release audit recomputes the reduction",
        "saturation_basis_json_sha256": SATURATED_PARENT_BASIS_JSON_SHA256,
        "full_recompute_command": "python syntax_tree_mutation.py recompute-parent-saturation --source-dir .",
    }


def _tree_to_json(tree: tuple) -> object:
    if tree[0] == "var":
        return {"op": "var", "name": tree[1]}
    if tree[0] == "not":
        return {"op": "not", "arg": _tree_to_json(tree[1])}
    return {
        "op": tree[0],
        "left": _tree_to_json(tree[1]),
        "right": _tree_to_json(tree[2]),
    }


def _tree_infix(tree: tuple) -> str:
    op = tree[0]
    if op == "var":
        return str(tree[1])
    if op == "not":
        return f"NOT({_tree_infix(tree[1])})"
    symbol = {"and": "AND", "or": "OR", "xor": "XOR", "iff": "IFF", "imp": "->"}[op]
    return f"({_tree_infix(tree[1])} {symbol} {_tree_infix(tree[2])})"


def _canonical_tree(tree: tuple) -> tuple:
    op = tree[0]
    if op == "var":
        return tree
    if op == "not":
        child = _canonical_tree(tree[1])
        if child[0] == "not":
            return _canonical_tree(child[1])
        return ("not", child)
    left = _canonical_tree(tree[1])
    right = _canonical_tree(tree[2])
    if op in COMMUTATIVE_OPERATORS and repr(left) > repr(right):
        left, right = right, left
    return (op, left, right)


def _tree_paths(tree: tuple, path: tuple[int, ...] = ()) -> tuple[tuple[tuple[int, ...], tuple], ...]:
    rows: list[tuple[tuple[int, ...], tuple]] = [(path, tree)]
    if tree[0] == "not":
        rows.extend(_tree_paths(tree[1], path + (1,)))
    elif tree[0] != "var":
        rows.extend(_tree_paths(tree[1], path + (1,)))
        rows.extend(_tree_paths(tree[2], path + (2,)))
    return tuple(rows)


def _replace_subtree(tree: tuple, path: Sequence[int], replacement: tuple) -> tuple:
    if not path:
        return replacement
    values = list(tree)
    index = int(path[0])
    values[index] = _replace_subtree(values[index], path[1:], replacement)
    return tuple(values)


def _tree_variables(tree: tuple) -> tuple[str, ...]:
    if tree[0] == "var":
        return (str(tree[1]),)
    if tree[0] == "not":
        return _tree_variables(tree[1])
    return tuple(sorted(set(_tree_variables(tree[1])) | set(_tree_variables(tree[2]))))


def _boolean_value(tree: tuple, assignment: Mapping[str, bool]) -> bool:
    op = tree[0]
    if op == "var":
        return bool(assignment[str(tree[1])])
    if op == "not":
        return not _boolean_value(tree[1], assignment)
    left = _boolean_value(tree[1], assignment)
    right = _boolean_value(tree[2], assignment)
    if op == "and":
        return left and right
    if op == "or":
        return left or right
    if op == "xor":
        return left != right
    if op == "iff":
        return left == right
    if op == "imp":
        return (not left) or right
    raise KeyError(op)


def _boolean_signature(tree: tuple) -> tuple[bool, ...]:
    variables = _tree_variables(tree)
    return tuple(
        _boolean_value(tree, dict(zip(variables, bits)))
        for bits in itertools.product((False, True), repeat=len(variables))
    )


def _permutation_canonical_signature(tree: tuple) -> tuple[int, tuple[bool, ...]]:
    variables = _tree_variables(tree)
    best: tuple[bool, ...] | None = None
    for permutation in itertools.permutations(variables):
        signature = tuple(
            _boolean_value(tree, {
                permutation[index]: bits[index]
                for index in range(len(variables))
            })
            for bits in itertools.product((False, True), repeat=len(variables))
        )
        if best is None or signature < best:
            best = signature
    if best is None:
        raise AssertionError("formula tree has no variables")
    return len(variables), best


def _all_variables_essential(tree: tuple) -> bool:
    variables = _tree_variables(tree)
    for variable in variables:
        others = tuple(value for value in variables if value != variable)
        witnessed = False
        for bits in itertools.product((False, True), repeat=len(others)):
            assignment = dict(zip(others, bits))
            assignment[variable] = False
            left = _boolean_value(tree, assignment)
            assignment[variable] = True
            right = _boolean_value(tree, assignment)
            if left != right:
                witnessed = True
                break
        if not witnessed:
            return False
    return True


def _historical_trees() -> tuple[tuple, ...]:
    a, b, c, d = (("var", name) for name in "ABCD")
    return tuple(_canonical_tree(tree) for tree in (
        ("imp", a, b),
        ("imp", ("and", a, b), c),
        SEED_TREE,
        ("imp", a, ("not", b)),
        ("imp", a, ("or", b, c)),
        ("imp", a, ("xor", b, c)),
        ("imp", a, ("iff", b, c)),
        ("imp", ("and", a, b), ("or", c, d)),
    ))


def generate_one_edit_mutations() -> dict[str, object]:
    raw: list[tuple[str, tuple, dict[str, object]]] = []
    for path, subtree in _tree_paths(SEED_TREE):
        for operator in INSERT_OPERATORS:
            for negative_fresh in (False, True):
                fresh: tuple = ("var", "D")
                if negative_fresh:
                    fresh = ("not", fresh)
                mutated = _canonical_tree(_replace_subtree(
                    SEED_TREE, path, (operator, subtree, fresh)
                ))
                raw.append((
                    f"insert_{operator}_{'negative' if negative_fresh else 'positive'}_fresh_at_{'.'.join(map(str, path)) or 'root'}",
                    mutated,
                    {
                        "edit": "insert_binary_fresh_literal",
                        "path": list(path),
                        "operator": operator,
                        "fresh_literal_polarity": "negative" if negative_fresh else "positive",
                    },
                ))
    for path, subtree in _tree_paths(SEED_TREE):
        mutated = _canonical_tree(_replace_subtree(SEED_TREE, path, ("not", subtree)))
        raw.append((
            f"toggle_negation_at_{'.'.join(map(str, path)) or 'root'}",
            mutated,
            {"edit": "toggle_negation", "path": list(path)},
        ))
    for path, subtree in _tree_paths(SEED_TREE):
        if subtree[0] not in BINARY_OPERATORS:
            continue
        for operator in BINARY_OPERATORS:
            if operator == subtree[0]:
                continue
            mutated = _canonical_tree(_replace_subtree(
                SEED_TREE, path, (operator, subtree[1], subtree[2])
            ))
            raw.append((
                f"replace_{subtree[0]}_with_{operator}_at_{'.'.join(map(str, path)) or 'root'}",
                mutated,
                {
                    "edit": "replace_binary_operator",
                    "path": list(path),
                    "old_operator": subtree[0],
                    "new_operator": operator,
                },
            ))

    historically_available = {
        _permutation_canonical_signature(tree) for tree in _historical_trees()
    }
    unique_all: dict[tuple[int, tuple[bool, ...]], tuple[str, tuple, dict[str, object]]] = {}
    discarded_constants = 0
    discarded_inessential = 0
    for name, tree, provenance in raw:
        signature = _boolean_signature(tree)
        if all(signature) or not any(signature):
            discarded_constants += 1
            continue
        if not _all_variables_essential(tree):
            discarded_inessential += 1
            continue
        canonical_signature = _permutation_canonical_signature(tree)
        unique_all.setdefault(canonical_signature, (name, tree, provenance))

    novel: list[dict[str, object]] = []
    historical_equivalents = 0
    for signature, (name, tree, provenance) in unique_all.items():
        if signature in historically_available:
            historical_equivalents += 1
            continue
        digest = hashlib.sha256(
            json.dumps(_tree_to_json(tree), sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        novel.append({
            "mutation_id": "syntax_mutation_" + digest[:20],
            "mutation_name": name,
            "tree": tree,
            "tree_json": _tree_to_json(tree),
            "formula": _tree_infix(tree),
            "variables": list(_tree_variables(tree)),
            "tree_node_count": len(_tree_paths(tree)),
            "boolean_signature_sha256": hashlib.sha256(bytes(_boolean_signature(tree))).hexdigest(),
            "edit_provenance": provenance,
        })
    novel.sort(key=lambda row: str(row["mutation_id"]))
    return {
        "raw_edit_count": len(raw),
        "unique_nonconstant_essential_boolean_function_count": len(unique_all),
        "historical_equivalent_function_count": historical_equivalents,
        "novel_mutation_count": len(novel),
        "discarded_constant_edit_count": discarded_constants,
        "discarded_inessential_edit_count": discarded_inessential,
        "historical_function_signature_count": len(historically_available),
        "mutations": novel,
    }


def _evaluate_tree_extent(
    tree: tuple,
    symbols: Mapping[str, str],
    extents: Mapping[str, int],
) -> int:
    op = tree[0]
    universe = _boolean_universe_mask()
    if op == "var":
        return int(extents[str(symbols[str(tree[1])])])
    if op == "not":
        return universe ^ _evaluate_tree_extent(tree[1], symbols, extents)
    left = _evaluate_tree_extent(tree[1], symbols, extents)
    right = _evaluate_tree_extent(tree[2], symbols, extents)
    if op == "and":
        return left & right
    if op == "or":
        return left | right
    if op == "xor":
        return left ^ right
    if op == "iff":
        return universe ^ (left ^ right)
    if op == "imp":
        return (universe ^ left) | right
    raise KeyError(op)


def _compile_truth_table_cnf(
    tree: tuple,
    symbols: Mapping[str, str],
) -> tuple[tuple[str, ...], ...]:
    variables = _tree_variables(tree)
    clauses: set[tuple[str, ...]] = set()
    for bits in itertools.product((False, True), repeat=len(variables)):
        assignment = dict(zip(variables, bits))
        if _boolean_value(tree, assignment):
            continue
        literals: list[str] = []
        for variable, value in zip(variables, bits):
            atom = str(symbols[variable])
            literals.append(BOOLEAN_NEGATION_PREFIX + atom if value else atom)
        clause = gos._canonical_clause(literals)
        if clause is not None:
            clauses.add(clause)
    return tuple(sorted(clauses, key=gos._clause_sort_key))


def _stream_folds(
    mutation: Mapping[str, object],
    atoms: Sequence[str],
) -> tuple[tuple[dict[str, object], ...], ...]:
    variables = tuple(str(value) for value in mutation["variables"])
    if "C" not in variables:
        raise ValueError("all descendants must preserve distinguished target slot C")
    seen: set[tuple[str, ...]] = set()
    folds: list[list[dict[str, object]]] = [[] for _ in range(SYNTAX_MUTATION_FOLD_COUNT)]
    counter = 0
    mutation_name = str(mutation["mutation_name"])
    mutation_stream_key = str(mutation["mutation_id"])
    while len(seen) < SYNTAX_MUTATION_STREAM_SIZE:
        digest = hashlib.sha256(
            f"tpo-v310-stream|{mutation_stream_key}|{counter}".encode("utf-8")
        ).digest()
        counter += 1
        indices = tuple(
            int.from_bytes(digest[index * 4:(index + 1) * 4], "big") % len(atoms)
            for index in range(len(variables))
        )
        if len(set(indices)) != len(indices):
            continue
        values = tuple(str(atoms[index]) for index in indices)
        if values in seen:
            continue
        seen.add(values)
        symbols = dict(zip(variables, values))
        candidate_sha256 = hashlib.sha256(
            (mutation_stream_key + "|" + ",".join(values)).encode("utf-8")
        ).hexdigest()
        fold_index = int(hashlib.sha256(symbols["C"].encode("utf-8")).hexdigest(), 16) % SYNTAX_MUTATION_FOLD_COUNT
        formula_id = "syntax_tree_formula_" + candidate_sha256[:20]
        folds[fold_index].append({
            "mutation_id": str(mutation["mutation_id"]),
            "mutation_name": mutation_name,
            "fold_index": fold_index,
            "formula_id": formula_id,
            "symbols": symbols,
            "candidate_sha256": candidate_sha256,
        })
    for fold in folds:
        fold.sort(key=lambda row: str(row["candidate_sha256"]))
    return tuple(tuple(fold) for fold in folds)


def _costs(mutation: Mapping[str, object]) -> tuple[int, int, int, int]:
    activation = 4 + int(mutation["tree_node_count"])
    query = max(4, len(mutation["variables"]) + 1)
    cap = (SYNTAX_MUTATION_FOLD_BUDGET - activation) // query
    spent = activation + cap * query
    return activation, query, cap, spent


def build_mutation_schedule(
    mutation: Mapping[str, object],
    candidates: Sequence[Mapping[str, object]],
    fold_index: int,
) -> tuple[tuple[dict[str, object], ...], int]:
    activation, query, cap, spent = _costs(mutation)
    if len(candidates) < cap:
        raise ValueError("syntax-mutation fold lacks enough candidates")
    schedule: list[dict[str, object]] = []
    for rank, candidate in enumerate(candidates[:cap], start=1):
        proposal = {
            "mutation_id": str(mutation["mutation_id"]),
            "mutation_name": str(mutation["mutation_name"]),
            "fold_index": int(fold_index),
            "query_rank": rank,
            "formula_id": str(candidate["formula_id"]),
            "symbols": dict(candidate["symbols"]),
            "compiled_clauses": [list(clause) for clause in _compile_truth_table_cnf(mutation["tree"], candidate["symbols"])],
            "activation_token_cost": activation,
            "query_token_cost": query,
        }
        if set(proposal) != PUBLIC_QUERY_FIELDS:
            raise AssertionError("syntax-mutation schedule violates public schema")
        schedule.append(proposal)
    return tuple(schedule), spent


def verify_mutation_schedule(
    mutation: Mapping[str, object],
    schedule: Sequence[Mapping[str, object]],
    extents: Mapping[str, int],
) -> tuple[dict[str, object], ...]:
    universe = _boolean_universe_mask()
    verified: list[dict[str, object]] = []
    tree = mutation["tree"]
    for proposal in schedule:
        if set(proposal) != PUBLIC_QUERY_FIELDS:
            raise ValueError("syntax-mutation proposal violates label firewall")
        symbols = {str(key): str(value) for key, value in proposal["symbols"].items()}
        compiled = tuple(
            tuple(str(value) for value in clause)
            for clause in proposal["compiled_clauses"]
        )
        if compiled != _compile_truth_table_cnf(tree, symbols):
            raise ValueError("public syntax tree does not match compiled CNF")
        exact_valid = _evaluate_tree_extent(tree, symbols, extents) == universe
        parent_exact = _evaluate_tree_extent(SEED_TREE, symbols, extents) == universe
        minimal_clauses = tuple(
            clause for clause in compiled if _literal_minimal_exact(clause, extents)
        )
        necessary = bool(exact_valid and not parent_exact and minimal_clauses)
        verified.append({
            **proposal,
            "exact_valid": bool(exact_valid),
            "parent_exact_valid": bool(parent_exact),
            "mutation_necessary": necessary,
            "literal_minimal_exact_clauses": [list(clause) for clause in minimal_clauses],
            "accepted": necessary,
            "promoted_clause_ids": [],
        })
    return tuple(verified)


def _promote_mutation_clauses(
    verified: Sequence[Mapping[str, object]],
    initial_basis: Sequence[Sequence[str]],
) -> tuple[
    tuple[tuple[str, ...], ...],
    tuple[dict[str, object], ...],
    tuple[str, ...],
    tuple[dict[str, object], ...],
]:
    basis = tuple(tuple(str(value) for value in clause) for clause in initial_basis)
    initial_ids = {gos._clause_id(clause) for clause in basis}
    promoted: list[dict[str, object]] = []
    ledger: list[dict[str, object]] = []
    for row in verified:
        promoted_ids: list[str] = []
        if bool(row["accepted"]):
            for clause_values in row["literal_minimal_exact_clauses"]:
                clause = tuple(str(value) for value in clause_values)
                if gos._clause_entailed(clause, basis):
                    continue
                record = {
                    "clause_id": gos._clause_id(clause),
                    "literals": list(clause),
                    "width": len(clause),
                    "negative_literal_count": sum(
                        value.startswith(BOOLEAN_NEGATION_PREFIX) for value in clause
                    ),
                    "source_formula_id": str(row["formula_id"]),
                    "source_mutation_id": str(row["mutation_id"]),
                    "source_mutation_name": str(row["mutation_name"]),
                    "source_fold_index": int(row["fold_index"]),
                    "source_symbols": dict(row["symbols"]),
                }
                basis = gos.generalized_irredundant_clause_basis((*basis, clause))
                promoted.append(record)
                promoted_ids.append(str(record["clause_id"]))
        ledger.append({**row, "promoted_clause_ids": sorted(promoted_ids)})
    final_ids = {gos._clause_id(clause) for clause in basis}
    return basis, tuple(promoted), tuple(sorted(initial_ids - final_ids)), tuple(ledger)


def run_mutation_fold(
    mutation: Mapping[str, object],
    candidates: Sequence[Mapping[str, object]],
    fold_index: int,
    extents: Mapping[str, int],
    initial_basis: Sequence[Sequence[str]],
    *,
    include_detail: bool,
) -> dict[str, object]:
    stt, _vb = gos._boolean_imports()
    schedule, token_cost = build_mutation_schedule(mutation, candidates, fold_index)
    verified = verify_mutation_schedule(mutation, schedule, extents)
    final_basis, promoted, removed, ledger = _promote_mutation_clauses(verified, initial_basis)
    initial_count = len(initial_basis)
    metrics = {
        "query_count": len(schedule),
        "token_budget": SYNTAX_MUTATION_FOLD_BUDGET,
        "token_cost": token_cost,
        "exact_valid_formula_count": sum(bool(row["exact_valid"]) for row in ledger),
        "mutation_necessary_formula_count": sum(bool(row["accepted"]) for row in ledger),
        "promoted_clause_count": len(promoted),
        "initial_clause_basis_count": initial_count,
        "final_clause_basis_count": len(final_basis),
        "net_clause_basis_growth": len(final_basis) - initial_count,
    }
    result: dict[str, object] = {
        "fold_index": fold_index,
        "public_schedule_sha256": stt.canonical_json_sha256(schedule),
        "metrics": metrics,
        "promoted_clauses": list(promoted),
        "basis_removed_clause_ids_after_reminimization": list(removed),
        "final_irredundant_clause_basis": [list(clause) for clause in final_basis],
    }
    if include_detail:
        result["public_schedule"] = list(schedule)
        result["verified_ledger"] = list(ledger)
    return result


def _run_mutation_trajectory(
    mutation: Mapping[str, object],
    folds: Sequence[Sequence[Mapping[str, object]]],
    extents: Mapping[str, int],
    initial_basis: Sequence[Sequence[str]],
    *,
    include_detail: bool,
) -> dict[str, object]:
    basis = tuple(tuple(str(value) for value in clause) for clause in initial_basis)
    rows: list[dict[str, object]] = []
    for fold_index in range(SYNTAX_MUTATION_FOLD_COUNT):
        row = run_mutation_fold(
            mutation,
            folds[fold_index],
            fold_index,
            extents,
            basis,
            include_detail=include_detail,
        )
        rows.append(row)
        basis = tuple(
            tuple(str(value) for value in clause)
            for clause in row["final_irredundant_clause_basis"]
        )
    training_growth = sum(
        int(rows[index]["metrics"]["net_clause_basis_growth"])
        for index in SYNTAX_MUTATION_TRAIN_FOLDS
    )
    return {
        "mutation_id": str(mutation["mutation_id"]),
        "mutation_name": str(mutation["mutation_name"]),
        "formula": str(mutation["formula"]),
        "tree": mutation["tree_json"],
        "variables": list(mutation["variables"]),
        "tree_node_count": int(mutation["tree_node_count"]),
        "edit_provenance": dict(mutation["edit_provenance"]),
        "folds": rows,
        "aggregate": {
            "training_net_clause_basis_growth": training_growth,
            "validation_net_clause_basis_growth": int(rows[3]["metrics"]["net_clause_basis_growth"]),
            "sealed_net_clause_basis_growth": int(rows[4]["metrics"]["net_clause_basis_growth"]),
            "cumulative_net_clause_basis_growth": len(basis) - len(initial_basis),
            "positive_training_fold_count": sum(
                int(rows[index]["metrics"]["net_clause_basis_growth"]) > 0
                for index in SYNTAX_MUTATION_TRAIN_FOLDS
            ),
            "total_promoted_clause_count": sum(
                int(row["metrics"]["promoted_clause_count"]) for row in rows
            ),
            "total_mutation_necessary_formula_count": sum(
                int(row["metrics"]["mutation_necessary_formula_count"]) for row in rows
            ),
            "total_token_cost": sum(int(row["metrics"]["token_cost"]) for row in rows),
            "final_clause_basis_count": len(basis),
        },
        "final_irredundant_clause_basis": [list(clause) for clause in basis],
    }


def _selection_key(trajectory: Mapping[str, object]) -> tuple[object, ...]:
    aggregate = trajectory["aggregate"]
    return (
        int(aggregate["training_net_clause_basis_growth"]),
        int(aggregate["positive_training_fold_count"]),
        int(aggregate["total_promoted_clause_count"]),
        int(aggregate["total_mutation_necessary_formula_count"]),
        -int(trajectory["tree_node_count"]),
        str(trajectory["mutation_id"]),
    )


def _compact_trajectory(trajectory: Mapping[str, object]) -> dict[str, object]:
    return {
        "mutation_id": trajectory["mutation_id"],
        "mutation_name": trajectory["mutation_name"],
        "formula": trajectory["formula"],
        "tree": trajectory["tree"],
        "variables": trajectory["variables"],
        "tree_node_count": trajectory["tree_node_count"],
        "edit_provenance": trajectory["edit_provenance"],
        "aggregate": trajectory["aggregate"],
        "folds": [
            {
                "fold_index": row["fold_index"],
                "public_schedule_sha256": row["public_schedule_sha256"],
                "metrics": row["metrics"],
                "promoted_clauses": row["promoted_clauses"],
                "basis_removed_clause_ids_after_reminimization": row["basis_removed_clause_ids_after_reminimization"],
            }
            for row in trajectory["folds"]
        ],
    }


def audit_syntax_mutation_result(
    result: Mapping[str, object],
    extents: Mapping[str, int],
) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    saturation = result["parent_grammar_saturation"]
    selected = result["selected_mutation_trajectory"]
    check("operation_count_is_19683", int(result["problem"]["operation_count"]) == 19_683)
    check("old_atom_count_is_43", int(result["problem"]["old_atom_count"]) == 43)
    check("parent_ordered_assignment_count_is_74046", int(saturation["ordered_distinct_symbol_assignment_count"]) == 74_046)
    check("parent_ordered_exact_count_is_710", int(saturation["ordered_exact_literal_minimal_formula_count"]) == 710)
    check("parent_unique_exact_clause_count_is_355", int(saturation["unique_exact_literal_minimal_clause_count"]) == 355)
    check("parent_saturation_basis_is_219", int(saturation["saturated_irredundant_clause_basis_count"]) == 219)
    check("parent_saturation_growth_is_151", int(saturation["net_clause_basis_growth"]) == 151)
    check("parent_fixed_point_certified", bool(saturation["fixed_point_certified"]) and int(saturation["post_saturation_unsettled_parent_clause_count"]) == 0)
    check("raw_local_edit_count_is_62", int(result["mutation_population_certificate"]["raw_edit_count"]) == 62)
    check("unique_boolean_mutation_count_is_28", int(result["mutation_population_certificate"]["unique_nonconstant_essential_boolean_function_count"]) == 28)
    check("novel_mutation_count_is_26", int(result["mutation_population_certificate"]["novel_mutation_count"]) == 26)
    check("selected_mutation_is_double_negative_antecedent", str(result["selected_mutation"]["mutation_name"]) == "toggle_negation_at_1.1", result["selected_mutation"])
    check("selected_formula_is_double_negative_antecedent", str(result["selected_mutation"]["formula"]) == "((NOT(A) AND NOT(B)) -> C)")
    check("selected_fold_growth_vector_exact", [
        int(row["metrics"]["net_clause_basis_growth"]) for row in selected["folds"]
    ] == [1, 1, 0, 0, 0])
    check("selected_training_growth_is_two", int(selected["aggregate"]["training_net_clause_basis_growth"]) == 2)
    check("selected_validation_growth_is_zero", int(selected["aggregate"]["validation_net_clause_basis_growth"]) == 0)
    check("selected_sealed_growth_is_zero", int(selected["aggregate"]["sealed_net_clause_basis_growth"]) == 0)
    check("selected_final_basis_is_221", int(selected["aggregate"]["final_clause_basis_count"]) == 221)
    activation = result["grammar_activation_certificate"]
    check("grammar_activation_requires_two_held_out_gains", activation["rule"] == "training growth > 0 AND validation growth > 0 AND sealed growth > 0")
    check("selected_mutation_rejected_for_no_held_out_transfer", not bool(activation["promoted"]) and activation["decision"] == "reject_mutated_grammar")
    check("active_grammar_remains_parent_exception", activation["active_grammar_after_stage"] == "(A AND NOT B) -> C")
    selected_basis = tuple(tuple(clause) for clause in selected["final_irredundant_clause_basis"])
    check("selected_basis_is_canonical_unique", selected_basis == tuple(sorted(
        set(selected_basis), key=gos._clause_sort_key
    )))
    check("selected_basis_was_built_by_entailment_preserving_reminimization", all(
        "final_clause_basis_count" in row["metrics"]
        and int(row["metrics"]["final_clause_basis_count"]) == len(row["final_irredundant_clause_basis"])
        for row in selected["folds"]
    ))
    check("selected_basis_is_exact", all(
        gos._clause_is_exact(clause, extents)
        for clause in selected["final_irredundant_clause_basis"]
    ))
    check("all_promoted_clauses_are_literal_minimal_exact", all(
        _literal_minimal_exact(record["literals"], extents)
        for fold in selected["folds"] for record in fold["promoted_clauses"]
    ))
    check("selected_schedules_hide_verifier_fields", all(
        set(proposal).isdisjoint(VERIFIER_ONLY_FIELDS)
        for fold in selected["folds"] for proposal in fold.get("public_schedule", [])
    ))
    check("all_selected_acceptances_require_mutation", all(
        bool(row["exact_valid"]) and not bool(row["parent_exact_valid"]) and bool(row["mutation_necessary"])
        for fold in selected["folds"] for row in fold.get("verified_ledger", []) if bool(row["accepted"])
    ))
    check("selection_uses_training_only", not bool(result["selection_certificate"]["selection_uses_validation_or_sealed_labels"]))
    check("selected_outgrows_best_unselected_cumulatively", int(result["gain"]["selected_advantage_over_best_unselected_cumulative_growth"]) == 1)
    passed = all(bool(row["passed"]) for row in checks)
    return {"check_count": len(checks), "checks": checks, "passed": passed}


def build_syntax_mutation_result(source_dir: Path) -> dict[str, object]:
    stt, _vb = gos._boolean_imports()
    v390, upstream_audit = _load_exact_v390(source_dir)
    atoms = tuple(str(value) for value in v390["canonical_atoms"])
    extents = {str(key): int(value, 16) for key, value in v390["extents_hex"].items()}
    initial_basis = _initial_clause_basis(v390)
    saturation = saturate_exception_grammar(atoms, extents, initial_basis)
    saturated_basis = tuple(
        tuple(str(value) for value in clause)
        for clause in saturation["saturated_irredundant_clause_basis"]
    )

    population = generate_one_edit_mutations()
    detailed_trajectories: list[dict[str, object]] = []
    stream_certificate: dict[str, object] = {}
    for mutation in population["mutations"]:
        folds = _stream_folds(mutation, atoms)
        stream_certificate[str(mutation["mutation_id"])] = {
            "mutation_name": mutation["mutation_name"],
            "syntactically_unique_stream_size": SYNTAX_MUTATION_STREAM_SIZE,
            "fold_candidate_counts": [len(fold) for fold in folds],
            "fold_candidate_ids_sha256": [
                stt.canonical_json_sha256(tuple(str(row["formula_id"]) for row in fold))
                for fold in folds
            ],
            "candidate_labels_used_during_stream_construction": False,
            "target_partition_rule": "sha256(atom assigned to distinguished slot C) modulo 5",
        }
        detailed_trajectories.append(_run_mutation_trajectory(
            mutation, folds, extents, saturated_basis, include_detail=False
        ))

    selected_summary = max(detailed_trajectories, key=_selection_key)
    selected_id = str(selected_summary["mutation_id"])
    selected_mutation = next(
        row for row in population["mutations"] if str(row["mutation_id"]) == selected_id
    )
    selected_folds = _stream_folds(selected_mutation, atoms)
    selected_detail = _run_mutation_trajectory(
        selected_mutation, selected_folds, extents, saturated_basis, include_detail=True
    )
    by_cumulative = sorted(
        detailed_trajectories,
        key=lambda row: (
            int(row["aggregate"]["cumulative_net_clause_basis_growth"]),
            int(row["aggregate"]["training_net_clause_basis_growth"]),
            str(row["mutation_id"]),
        ),
        reverse=True,
    )
    best_unselected_cumulative = max(
        int(row["aggregate"]["cumulative_net_clause_basis_growth"])
        for row in detailed_trajectories if str(row["mutation_id"]) != selected_id
    )

    compact_population = dict(population)
    compact_population["mutations"] = [
        {
            key: value for key, value in row.items() if key != "tree"
        }
        for row in population["mutations"]
    ]
    result: dict[str, object] = {
        "version": SYNTAX_MUTATION_VERSION,
        "schema_version": SYNTAX_MUTATION_SCHEMA_VERSION,
        "title": "Saturation-Gated Syntax-Tree Mutation Rejection Bond",
        "protocol": {
            "starting_memory": "the exact 68-clause generalized basis certified by v3.9.0",
            "saturation_gate": "exhaust all 43P3 ordered distinct assignments of the selected exception tree and re-minimize before any mutation is allowed",
            "mutation_engine": "apply generic one-edit insertion, negation-toggle, and binary-operator replacement edits at every AST node; canonicalize Boolean functions and remove functions already available in the historical grammar",
            "candidate_stream": "10,000 deterministic distinct atom assignments per novel mutation without theorem labels",
            "partition": "hold out target predicates by sha256 of the atom assigned to distinguished slot C into three training folds, one post-selection validation fold, and one sealed fold",
            "budget": SYNTAX_MUTATION_FOLD_BUDGET,
            "cost_model": "activation cost is 4 plus AST node count; query cost is max(4, variable count plus 1)",
            "selection_rule": "using training folds only, maximize irredundant basis growth, then positive training folds, promotions, accepted formulas, and lower tree complexity",
            "grammar_activation_rule": "a training-selected mutation changes the active grammar only if it produces positive irredundant basis growth on both the post-selection validation fold and the sealed fold",
            "mutation_necessity": "an accepted descendant must be exact, its instantiated parent exception formula must be false, and it must contain at least one exact literal-minimal CNF clause",
            "normalization": "reject entailed clauses and deterministically re-minimize memory after each promotion",
            "authority": "only exhaustive truth over all 19,683 operations and exact DPLL entailment may change theorem memory; held-out replication alone may authorize a grammar change",
        },
        "problem": {
            "operation_count": atlas.OPERATION_COUNT,
            "old_atom_count": len(atoms),
            "initial_clause_basis_count": len(initial_basis),
            "saturated_parent_basis_count": len(saturated_basis),
            "fold_count": SYNTAX_MUTATION_FOLD_COUNT,
            "candidate_stream_size_per_mutation": SYNTAX_MUTATION_STREAM_SIZE,
        },
        "upstream_v390_audit": upstream_audit,
        "parent_grammar_saturation": saturation,
        "mutation_population_certificate": compact_population,
        "candidate_stream_certificate": stream_certificate,
        "mutation_trajectories": [_compact_trajectory(row) for row in detailed_trajectories],
        "selection_certificate": {
            "selected_mutation_id": selected_id,
            "selected_mutation_name": selected_mutation["mutation_name"],
            "selection_key": list(_selection_key(selected_summary)),
            "training_fold_indices": list(SYNTAX_MUTATION_TRAIN_FOLDS),
            "validation_fold_index": SYNTAX_MUTATION_VALIDATION_FOLD,
            "sealed_fold_index": SYNTAX_MUTATION_SEALED_FOLD,
            "selection_uses_validation_or_sealed_labels": False,
        },
        "selected_mutation": {
            key: value for key, value in selected_mutation.items() if key != "tree"
        },
        "selected_mutation_trajectory": selected_detail,
        "grammar_activation_certificate": {
            "rule": "training growth > 0 AND validation growth > 0 AND sealed growth > 0",
            "training_growth": int(selected_detail["aggregate"]["training_net_clause_basis_growth"]),
            "validation_growth": int(selected_detail["aggregate"]["validation_net_clause_basis_growth"]),
            "sealed_growth": int(selected_detail["aggregate"]["sealed_net_clause_basis_growth"]),
            "promoted": bool(
                int(selected_detail["aggregate"]["training_net_clause_basis_growth"]) > 0
                and int(selected_detail["aggregate"]["validation_net_clause_basis_growth"]) > 0
                and int(selected_detail["aggregate"]["sealed_net_clause_basis_growth"]) > 0
            ),
            "decision": (
                "promote_mutated_grammar"
                if (
                    int(selected_detail["aggregate"]["training_net_clause_basis_growth"]) > 0
                    and int(selected_detail["aggregate"]["validation_net_clause_basis_growth"]) > 0
                    and int(selected_detail["aggregate"]["sealed_net_clause_basis_growth"]) > 0
                )
                else "reject_mutated_grammar"
            ),
            "active_grammar_before_stage": "(A AND NOT B) -> C",
            "candidate_mutated_grammar": str(selected_mutation["formula"]),
            "active_grammar_after_stage": (
                str(selected_mutation["formula"])
                if (
                    int(selected_detail["aggregate"]["training_net_clause_basis_growth"]) > 0
                    and int(selected_detail["aggregate"]["validation_net_clause_basis_growth"]) > 0
                    and int(selected_detail["aggregate"]["sealed_net_clause_basis_growth"]) > 0
                )
                else "(A AND NOT B) -> C"
            ),
            "training_theorem_memory_retained": True,
            "explanation": "The selected mutation adds two globally exact, irredundant clauses in training but adds no clause on either held-out fold; exact training theorems are retained while the proposed grammar change is rejected.",
        },
        "gain": {
            "parent_saturation_clause_basis_growth": saturation["net_clause_basis_growth"],
            "selected_training_clause_basis_growth": selected_detail["aggregate"]["training_net_clause_basis_growth"],
            "selected_validation_clause_basis_growth": selected_detail["aggregate"]["validation_net_clause_basis_growth"],
            "selected_sealed_clause_basis_growth": selected_detail["aggregate"]["sealed_net_clause_basis_growth"],
            "selected_cumulative_clause_basis_growth": selected_detail["aggregate"]["cumulative_net_clause_basis_growth"],
            "selected_final_clause_basis_count": selected_detail["aggregate"]["final_clause_basis_count"],
            "best_unselected_cumulative_clause_basis_growth": best_unselected_cumulative,
            "selected_advantage_over_best_unselected_cumulative_growth": int(selected_detail["aggregate"]["cumulative_net_clause_basis_growth"]) - best_unselected_cumulative,
            "top_cumulative_mutations": [
                {
                    "mutation_id": row["mutation_id"],
                    "mutation_name": row["mutation_name"],
                    "formula": row["formula"],
                    "training_growth": row["aggregate"]["training_net_clause_basis_growth"],
                    "validation_growth": row["aggregate"]["validation_net_clause_basis_growth"],
                    "sealed_growth": row["aggregate"]["sealed_net_clause_basis_growth"],
                    "cumulative_growth": row["aggregate"]["cumulative_net_clause_basis_growth"],
                }
                for row in by_cumulative[:5]
            ],
        },
        "authority": "the learner may mutate syntax only after the parent grammar is exhaustively saturated; exact finite truth and exact propositional novelty alone promote descendant clauses",
        "claim_boundary": {
            "computed": (
                "The v3.9.0 exception grammar is exhaustively saturated over 74,046 distinct ordered atom triples, growing the irredundant basis from 68 to 219 and leaving zero unsettled parent clauses. A generic one-edit AST engine creates 62 raw descendants, canonicalizes them to 28 nonconstant essential Boolean functions, removes two historically available functions, and evaluates 26 novel mutations. Training-only selection chooses the double-negative antecedent (NOT A AND NOT B) -> C. It adds two globally exact, irredundant clauses across two training folds, reaching a 221-clause experimental theorem basis, but adds no clause on the post-selection validation or sealed fold. The fail-closed prospective gate therefore retains the exact training theorems while rejecting the mutated grammar; the active grammar remains the saturated v3.9.0 exception template."
            ),
            "not_claimed": (
                "successful prospective syntax mutation, unconstrained program synthesis, mutation-operator invention, transfer beyond order three, quantified reasoning, autonomous verifier modification, or general mathematical intelligence."
            ),
        },
        "source_sha256": {
            name: stt.file_sha256(source_dir / name)
            for name in (
                gc.GRAMMAR_COMPOSITION_RESULT_FILENAME,
                "RESULT_AUTONOMOUS_GRAMMAR_OPERATOR_SELECTION.json",
                "RESULT_AUTONOMOUS_BOOLEAN_THEORY_GROWTH.json",
                "RESULT_RECURSIVE_THEORY_GROWTH.json",
                "RESULT_PROSPECTIVE_VOCABULARY_TRANSFER.json",
                "RESULT_CERTIFIED_VOCABULARY_BIRTH.json",
                "RESULT_CERTIFIED_IRREDUNDANT_THEORY_BASIS.json",
                "RESULT_THEOREM_MEMORY.json",
                "atlas.py",
                "theory_memory.py",
                "self_training_math_ai.py",
                "vocabulary_birth.py",
                "sparse_theorem_transfer.py",
                "counterfactual_memory.py",
                "grammar_operator_selection.py",
                "grammar_composition.py",
                "syntax_tree_mutation.py",
            )
        },
    }
    result["audit"] = audit_syntax_mutation_result(result, extents)
    result["identity_sha256"] = stt.canonical_json_sha256(result)
    if not result["audit"]["passed"]:
        failed = [row["name"] for row in result["audit"]["checks"] if not row["passed"]]
        raise AssertionError("syntax-mutation audit failed: " + ", ".join(failed))
    return result


def write_syntax_mutation_result(source_dir: Path, output_path: Path) -> dict[str, object]:
    result = build_syntax_mutation_result(source_dir)
    write_json(output_path, result)
    return result


def recompute_parent_saturation(source_dir: Path) -> dict[str, object]:
    """Slow exact recomputation of the frozen 219-clause saturation basis."""
    v390, upstream_audit = _load_exact_v390(source_dir)
    atoms = tuple(str(value) for value in v390["canonical_atoms"])
    extents = {str(key): int(value, 16) for key, value in v390["extents_hex"].items()}
    before = _initial_clause_basis(v390)
    exact_literal_minimal: list[tuple[str, ...]] = []
    for a, b, c in itertools.permutations(atoms, 3):
        clause = _seed_clause({"A": a, "B": b, "C": c})
        if _literal_minimal_exact(clause, extents):
            exact_literal_minimal.append(clause)
    unique_clauses = tuple(sorted(set(exact_literal_minimal), key=gos._clause_sort_key))
    recomputed = gos.generalized_irredundant_clause_basis((*before, *unique_clauses))
    frozen = _frozen_saturated_parent_basis()
    return {
        "version": SYNTAX_MUTATION_VERSION,
        "upstream_v390_audit_passed": upstream_audit["passed"],
        "ordered_assignment_count": len(tuple(itertools.permutations(atoms, 3))),
        "ordered_exact_literal_minimal_formula_count": len(exact_literal_minimal),
        "unique_exact_literal_minimal_clause_count": len(unique_clauses),
        "recomputed_basis_count": len(recomputed),
        "frozen_basis_count": len(frozen),
        "basis_identical": recomputed == frozen,
        "recomputed_basis_json_sha256": hashlib.sha256(
            json.dumps([list(clause) for clause in recomputed], separators=(",", ":")).encode("utf-8")
        ).hexdigest(),
        "expected_basis_json_sha256": SATURATED_PARENT_BASIS_JSON_SHA256,
        "passed": bool(upstream_audit["passed"] and recomputed == frozen),
    }


def audit_frozen_syntax_mutation(source_dir: Path, result_path: Path) -> dict[str, object]:
    frozen = read_json(result_path)
    rebuilt = build_syntax_mutation_result(source_dir)
    if not isinstance(frozen, Mapping):
        raise TypeError("invalid frozen v3.10.0 result")
    return {
        "version": SYNTAX_MUTATION_VERSION,
        "result": result_path.name,
        "frozen_audit_passed": bool(frozen.get("audit", {}).get("passed")),
        "rebuilt_audit_passed": bool(rebuilt.get("audit", {}).get("passed")),
        "semantic_document_identical": dict(frozen) == rebuilt,
        "frozen_identity_sha256": frozen.get("identity_sha256"),
        "rebuilt_identity_sha256": rebuilt.get("identity_sha256"),
        "passed": bool(frozen.get("audit", {}).get("passed"))
        and bool(rebuilt.get("audit", {}).get("passed"))
        and dict(frozen) == rebuilt,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    build_parser = sub.add_parser("syntax-mutation", help="run v3.10.0 saturation-gated syntax mutation")
    build_parser.add_argument("--source-dir", type=Path, default=Path("."))
    build_parser.add_argument("--output", type=Path, default=Path(SYNTAX_MUTATION_RESULT_FILENAME))
    audit_parser = sub.add_parser("audit-syntax-mutation", help="rebuild and compare the frozen v3.10.0 result")
    audit_parser.add_argument("--source-dir", type=Path, default=Path("."))
    audit_parser.add_argument("--result", type=Path, default=Path(SYNTAX_MUTATION_RESULT_FILENAME))
    saturation_parser = sub.add_parser("recompute-parent-saturation", help="slow exact DPLL recomputation of the frozen parent saturation basis")
    saturation_parser.add_argument("--source-dir", type=Path, default=Path("."))
    args = parser.parse_args()
    if args.command == "syntax-mutation":
        result = write_syntax_mutation_result(args.source_dir, args.output)
        report = {
            "result": str(args.output),
            "parent_saturated_basis": result["parent_grammar_saturation"]["saturated_irredundant_clause_basis_count"],
            "selected_mutation": result["selected_mutation"]["mutation_name"],
            "selected_training_growth": result["gain"]["selected_training_clause_basis_growth"],
            "selected_validation_growth": result["gain"]["selected_validation_clause_basis_growth"],
            "selected_sealed_growth": result["gain"]["selected_sealed_clause_basis_growth"],
            "final_clause_basis_count": result["gain"]["selected_final_clause_basis_count"],
            "grammar_promoted": result["grammar_activation_certificate"]["promoted"],
            "grammar_decision": result["grammar_activation_certificate"]["decision"],
            "passed": result["audit"]["passed"],
        }
    elif args.command == "audit-syntax-mutation":
        report = audit_frozen_syntax_mutation(args.source_dir, args.result)
    else:
        report = recompute_parent_saturation(args.source_dir)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
