import Basis.Verwijzing
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.Overtredingen

/-!
# Uitvoeringsbesluit ex artikel 437, eerste lid, Sr

Bron: BWBR0005381, toestand 2013-01-01_0, geldend op 9 februari 2024. Art. 1 en 2.

`aanwijzing` vult de parameter `Art437_Aanwijzing` van het Wetboek van Strafrecht in. APV 2:32 en
2:66–2:68 gebruiken die.
-/

namespace Wetgeving.UitvoeringsbesluitArt437

open Wetgeving.WetboekVanStrafrecht

/-- Art. 1 lid 1: de goederen waarin de aangewezen handelaar handelt. -/
@[artikel "1" 1]
inductive Goed where
  | gebruikt
  | ongeregeld
  /-- Lid 2: ook legeringen en metalloïden. -/
  | metaal
  | edelsteen
  | uurwerk
  | kunstvoorwerp
  | auto
  | motorfiets
  | bromfiets
  | fiets
  | fotoFilmRadioAudioOfVideoapparatuur
  | apparatuurAutomatischeRegistratie
  /-- Nieuw en niet genoemd. -/
  | overig
  deriving DecidableEq, Repr

def Goed.aangewezen : Goed → Bool
  | .overig => false
  | _ => true

/-- Iemand die goederen opkoopt of verhandelt. -/
structure Handelaar where
  /-- Opkoper of handelaar. -/
  opkoperOfHandelaar : Bool
  goederen : List Goed
  deriving DecidableEq, Repr

/-- Art. 1 lid 1: de aangewezen handelaren. Interpretatiekeuzes: "gebruikte en ongeregelde goederen"
noemt twee soorten, niet één soort met beide eigenschappen; de genoemde soorten daarna (metalen,
auto's, fietsen enz.) tellen ook als zij nieuw zijn. -/
@[artikel "1" 1]
def art1_aangewezen (h : Handelaar) : Bool :=
  h.opkoperOfHandelaar && h.goederen.any Goed.aangewezen

/-- Koppelpunt: de aanwijzing krachtens art. 437 lid 1 Sr. -/
def aanwijzing : Art437_Aanwijzing Handelaar where
  aangewezen h := art1_aangewezen h = true

instance (h : Handelaar) : Decidable (art437_lid1_handelaar aanwijzing h) :=
  inferInstanceAs (Decidable (art1_aangewezen h = true))

/-- Een inkoop door een aangewezen handelaar. -/
structure Inkoop where
  koperOfKoperlegering : Bool
  contantBetaald : Bool
  /-- Het document waarmee de handelaar de identiteit van de aanbieder controleerde. -/
  gecontroleerdMet : Option WetOpDeIdentificatieplicht.Document := none

/-- Art. 2 lid 1: bij contante betaling van koper en koperlegeringen is identiteitscontrole nodig. -/
@[artikel "2" 1]
def art2_lid1_controleNodig (i : Inkoop) : Bool := i.koperOfKoperlegering && i.contantBetaald

/-- Art. 2 lid 1: nageleefd met een identiteitsbewijs in de zin van art. 1 WID. -/
@[artikel "2" 1]
def art2_lid1_nageleefd (i : Inkoop) : Bool :=
  !art2_lid1_controleNodig i || i.gecontroleerdMet.any WetOpDeIdentificatieplicht.art1_identiteitsbewijs

/-- Een aantekening in het inkoopregister, art. 2 lid 2 onder a–f. -/
structure Aantekening where
  a_volgnummer : Bool
  b_datumVerkrijging : Bool
  /-- c: omschrijving, met soort, merk en nummer voor zover mogelijk. -/
  c_omschrijving : Bool
  d_koopprijsOfVoorwaarden : Bool
  e_naamEnAdres : Bool
  /-- f: omschrijving en nummer van het identiteitsdocument. -/
  f_document : Bool
  onverwijld : Bool
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: het register voldoet, voor deze inkoop. Onderdeel f geldt alleen bij contant betaald
koper. -/
@[artikel "2" 2]
def art2_lid2_voldoet (doorlopend gewaarmerktDoorOfNamensBurgemeester : Bool) (i : Inkoop)
    (a : Aantekening) : Bool :=
  doorlopend && gewaarmerktDoorOfNamensBurgemeester && a.onverwijld && a.a_volgnummer &&
    a.b_datumVerkrijging && a.c_omschrijving && a.d_koopprijsOfVoorwaarden && a.e_naamEnAdres &&
    (!art2_lid1_controleNodig i || a.f_document)

/-- Een handelaar in tweedehands goederen is aangewezen; een winkel met alleen nieuwe, niet genoemde
goederen niet. -/
example : art1_aangewezen ⟨true, [.gebruikt]⟩ = true ∧ art1_aangewezen ⟨true, [.overig]⟩ = false := by
  decide

/-- Een fietsenwinkel die alleen nieuwe fietsen verkoopt valt naar de letter onder de aanwijzing. -/
example : art437_lid1_handelaar aanwijzing ⟨true, [.fiets]⟩ := by decide

/-- Oud ijzer contant inkopen vraagt geen identiteitscontrole; koper wel. -/
example : art2_lid1_controleNodig ⟨false, true, none⟩ = false ∧
    art2_lid1_controleNodig ⟨true, true, none⟩ = true := by decide

end Wetgeving.UitvoeringsbesluitArt437
