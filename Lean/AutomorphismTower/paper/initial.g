# Start only with permutations. The four conjugates of y by x generate the
# even subspace of the permutation module on four points. The action on this
# subspace is a single unipotent Jordan block of size three.
x := (1,2,3,4)(5,6,7,8);;
y := (1,5)(2,6);;
P := Group(x,y);;
H := DirectProduct(ElementaryAbelianGroup(IsPermGroup,16),P);;
G := DirectProduct(DihedralGroup(IsPermGroup,6),
                   DihedralGroup(IsPermGroup,10),
                   DihedralGroup(IsPermGroup,14),
                   DihedralGroup(IsPermGroup,22), H);;
CheckTower := function(test, description)
    if not test then Error(description); fi;
    Print("pass   ",description,"\n");
end;;
CheckTower(Size(P)=32 and Size(Center(P))=2,"order and center of P");
CheckTower(Size(G)=9461760 and Size(Center(G))=32,"order and center of G0");
CheckTower(Size(DerivedSubgroup(DerivedSubgroup(G)))=1,"metabelian G0");
CheckTower(Size(AutomorphismGroup(H))=2^18*20160,"automorphism order for C2^4 x P");
AG := AutomorphismGroup(G);;
CheckTower(Size(AG)=554400*2^38*20160,"full automorphism order for G0");
Print("G1 order = ",Size(AG),"\n");
CheckTower(Size(Center(AG))=32,"center order for G1");
QUIT;
