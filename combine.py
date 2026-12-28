"""Combine the two verified PDFs for submission. Run beside both component PDFs."""
from pathlib import Path
import logging
import argparse
from pypdf import PdfReader, PdfWriter
from pypdf.constants import PageLabelStyle
logging.getLogger("pypdf").setLevel(logging.ERROR)
root=Path(__file__).resolve().parent
def read(part):
    return PdfReader(root/("graph-profiles"+part+".pdf"),strict=True)
a,b=read(""),read("-supplement")
out=root/"graph-profiles-submission.pdf"
na,nb=len(a.pages),len(b.pages)
assert not set(a.named_destinations).intersection(b.named_destinations)
if not __debug__:
    raise RuntimeError("Enable assertions")
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="check the existing submission without changing it")
if not parser.parse_args().check:
    writer=PdfWriter()
    writer.append(a,outline_item="Article")
    writer.append(b,outline_item="Supplementary proofs and Lean statements")
    writer.set_page_label(0,na-1,style=PageLabelStyle.DECIMAL,start=1)
    writer.set_page_label(na,na+nb-1,style=PageLabelStyle.DECIMAL,prefix="S",start=1)
    writer.add_metadata({"/Title":a.metadata.title,"/Author":a.metadata.author,
                         "/Subject":"Induced subgraph counts and limiting profiles. Article and supplementary proofs.",
                         "/Keywords":"induced subgraphs, clique counts, extremal graph theory, graph enumeration, Lean"})
    writer.write(out)
reader=PdfReader(out,strict=True)
assert reader.metadata.title==a.metadata.title
assert reader.metadata.author==a.metadata.author==b.metadata.author
assert len(reader.pages)==na+nb
assert reader.page_labels==[str(i+1) for i in range(na)]+["S"+str(i+1) for i in range(nb)]
def links(doc, offset):
    result=[]
    for i,pg in enumerate(doc.pages):
        for ann in pg.get("/Annots",[]):
            lnk=ann.get_object()
            if lnk.get("/Subtype")!="/Link":continue
            action=lnk.get("/A",{})
            if "/URI" in action:
                uri=str(action["/URI"])
                assert uri.startswith(("http://","https://")),uri
                target=uri
            else:
                dst=action.get("/D",lnk.get("/Dest"))
                if isinstance(dst,str):
                    assert dst in doc.named_destinations,dst
                    n=doc.get_destination_page_number(doc.named_destinations[dst])
                else:
                    n=doc.get_page_number(dst[0].get_object())
                assert n is not None and 0<=n<len(doc.pages)
                target=offset+n
            result.append((i+offset,target,tuple(lnk["/Rect"])))
    return result
la=links(a,0)+links(b,na)
lb=links(reader,0)
assert len(la)==len(lb) and la==lb,(len(la),len(lb),[(x,y) for x,y in zip(la,lb) if x!=y][:1])
def outlines(doc,tree,offset=0):
    for item in tree:
        if isinstance(item,list):
            yield from outlines(doc,item,offset)
        else:
            yield item.title,doc.get_destination_page_number(item)+offset
for i,src in enumerate([a,b]):
    shift=[0,na][i]
    assert list(outlines(reader, reader.outline[2*i+1]))==list(outlines(src,src.outline,shift))
for i,src in enumerate([*a.pages,*b.pages]):
    page=reader.pages[i]
    assert page.get_contents().get_data()==src.get_contents().get_data(),i
    assert page.mediabox==src.mediabox
print("Article",na,"pages, supplement",nb,"pages.")
print(len(la),"links matched by page, target and location.")
print(len(list(outlines(reader,reader.outline))),"bookmarks, page labels and page contents checked.")
