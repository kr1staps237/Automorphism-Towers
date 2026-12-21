# Check the two inputs to the automorphism calculation of Lemma 6.
# This is a component check. It uses Lemma 6 to combine the answers.
#
# The seed P is the semidirect product in Theorem 1. Conjugates of y
# generate the even binary subspace of dimension three. The 4-cycle x
# acts there as a unipotent Jordan block of size three.

CheckStep := function(test, description)
    if not test then Error(description); fi;
    Print("pass   ",description,"\n");
end;;

x := (1,2,3,4)(5,6,7,8);;
y := (1,5)(2,6);;
P := Group(x,y);;
H0 := DirectProduct(ElementaryAbelianGroup(IsPermGroup,16),P);;
points := AsList(H0);;
B := Center(H0);;
Gm := Group(List(GeneratorsOfGroup(AutomorphismGroup(H0)),
                 a -> Permutation(a,points,OnPoints)));;
Trans := Group(List(MinimalGeneratingSet(B),
                    v -> Permutation(v,points,OnRight)));;
CheckStep(Size(Gm)=2^18*20160 and Size(Trans)=32,"Gamma and translations");
CheckStep(Size(ClosureGroup(Gm,Trans))=32*Size(Gm),"split extension");
rho := ActionHomomorphism(Gm,List(AsList(B),v->Position(points,v)),OnPoints);;
M := Kernel(rho);;
ZM := Center(M);;
CheckStep(Size(Image(rho))=16*20160,"action on B");
CheckStep(Size(M)=2^14 and Size(ZM)=32 and Size(Center(Gm))=2,
          "kernel, center of kernel, center of Gamma");

# A crossed map gives a graph complement in Trans semidirect Gamma.
# Pick generators of Gamma. The five bits per lift describe arbitrary
# translation changes. Each word raised to the order of its projection
# gives five homogeneous binary linear equations. The search for useful
# words only affects running time. The rank proves the upper bound.
# For the matching lower bound, test the lifts for a basis of the entire
# nullspace. Their generated subgroups project onto Gamma. Equality of
# orders proves that projection is an isomorphism. Containment of ZM
# proves that the crossed maps are zero there.
CocycleRank := function(G,T,Z)
    local gm, marks, n, field, bits, elts, lift, tests, rows, rs, word,
          ord, columns, k, null, vector, graph;
    gm := SmallGeneratingSet(G);
    marks := MinimalGeneratingSet(T);
    if Length(marks)<>5 then Error("translation dimension"); fi;
    field := GF(2);
    n := 5*Length(gm);
    bits := List([0..31],i->List([1..5],
                 j->RemInt(QuoInt(i,2^(j-1)),2)*One(field)));
    elts := List(bits,b->Product(Filtered([1..5],j->b[j]<>Zero(field)),
                                j->marks[j],()));
    lift := v->List([1..Length(gm)],
         i->gm[i]*Product(Filtered([1..5],
                   j->v[5*(i-1)+j]<>Zero(field)), j->marks[j],()));
    tests := List(IdentityMat(n,field),lift);
    rows := [];
    rs := RandomSource(IsMersenneTwister,113);
    for k in [1..2000] do
        word := List([1..30],i->Random(rs,[1..Length(gm)]));
        ord := Order(Product(word,j->gm[j],()));
        columns := List(tests,l->bits[Position(elts,
                                Product(word,j->l[j],())^ord)]);
        Append(rows,TransposedMat(columns));
        if RankMat(rows)>=n-7 then break; fi;
    od;
    null := NullspaceMat(TransposedMat(rows));
    CheckStep(Length(null)=7,"relation matrix has nullity seven");
    for vector in null do
        graph := Group(lift(vector));
        if Size(graph)<>Size(G) or not IsSubset(graph,Z) then
            Error("lift is not a graph vanishing on the designated center");
        fi;
    od;
    Print("pass   all seven basis lifts are graphs vanishing on ZM\n");
    return Length(null);
end;;

dimT := CocycleRank(Gm,Trans,ZM);;
full := AutomorphismGroup(Gm);;
stab := Stabilizer(full,ZM,function(U,g) return Image(g,U); end);;
CheckStep(Size(stab)=2^19*20160,"stabilizer in Aut(Gamma)");
CheckStep(Size(full)=Size(stab),"at this step the stabilizer is all of Aut(Gamma)");
autorder := 2^(4*dimT)*Size(stab)*16*20160;;
Print("Lemma 6 gives the variable automorphism order ",autorder,"\n");
G2order := 554400*32^4*autorder;;
CheckStep(G2order=532027362974235358996049134878720000,
          "resulting order of G2");
QUIT;
